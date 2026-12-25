/-
The kernel of the fast paths of the binary64 `exp10m1` (`Mathri.Expm1.M1Ker`):

    s = fma(x, INV, SH);  k = s - SH        INV ≈ 512·log2 10, SH = 1.5·2^52
    r = fma(-k, L2L, fma(-k, L2H, x))       x - k·log10 2/512, |r| ≤ 2^-11.73 (`Mathri.Exp10.quick10Red`)
    t, lam                                  2^(k/512) = t·(1 + lam), t with 42 bits, from the word of s
    P = fma(r², fma(r, D4, D3), fma(r, D2, D1))            the polynomial of `exp10_cr`'s first stage
    q = fma(r, P, fma(lam, r·D1, lam))

`t - 1` is exact and `t + t·q` within `4.82·2^-63·t` of `10^x`, with no axiom, for `|x| < 270`
(`ker10_ok`).
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Exp2m1.F64.Ker
public import Mathri.Expm1.F64.M1WideEnd
import Mathri.Exp10.F64.CR.Quick
import Mathri.Exp10.Real
import Mathri.Expm1.F64.Ker
import Mathri.Expm1.F64.KerB
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp10 Mathri.Expm1 Mathri.Exp2m1 FloatLib.Floats
open Mathri.Exp (wSH52)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel as a program. -/
def ker10 (T : List (BitVec 64)) : M1Ker where
  -- [q, P, r2, lam, t, i, v, r, k, s, x]
  Γ := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ (.succ (.succ .zero)))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k*log10(2)/512 + r, k an integer (log10(2)/512 in two parts).") <|
    .note (.rem "k is in the low bits of s = x*512/log10(2) + 1.5*2^52.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wQInv10) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- r: [r, k, s, x]
    (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L10) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H10) (v# 2)))
    -- v: [v, r, k, s, x]
    (.let_ "v" (.bits64 (v# 2))
      (quickTabIR T
        -- r2: [r2, lam, t, i, v, r, k, s, x]
        (.note (.rem "\nq = r*P(r) + tr*10^r, with r*P(r) = 10^r - 1.") <|
          .note (.rem "10^x - 1 = (t - 1) + t*q.") <|
          .let_ "r2" (.mul64 (v# 4) (v# 4))
        -- P: [P, r2, lam, t, i, v, r, k, s, x]
        (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 quickW10.wC4) (.f64 quickW10.wC3))
            (.fma64 (v# 5) (.f64 quickW10.wC2) (.f64 quickW10.wC1)))
        -- q: [q, P, r2, lam, t, i, v, r, k, s, x]
        (.let_ "q" (.fma64 (v# 6) (v# 0) (.fma64 (v# 2) (.mul64 (v# 6) (.f64 quickW10.wC1)) (v# 2)))
          c)))))))
  env := fun x =>
    let s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
    let k := s - d64 wSH52
    let r := ExecFloat.Binary.fma (-k) (d64 wQL2L10) (ExecFloat.Binary.fma (-k) (d64 wQL2H10) x)
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (ker2QF quickW10 r (quickTrF T v)) (.cons (quickPF quickW10 r) (.cons (r * r)
      (.cons (quickTrF T v) (.cons (quickTF T v) (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons r
        (.cons k (.cons s (.cons x .nil))))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

private theorem ln10_abs : |Real.log 10| ≤ 23025851 / 10 ^ 7 := by
  rw [abs_of_pos Mathri.Exp10.log10_pos]
  have := Mathri.Exp10.ln10_mem.2; unfold Mathri.Exp10.ln10Hi at this; push_cast at this
  norm_num at this ⊢; linarith only [this]

/-- **The kernel keeps `M1W`** on `|x| < 270`. -/
theorem ker10_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 270) :
    M1W ((ker10 T).T x) ((ker10 T).Q x) ((10 : ℝ) ^ val x - 1) (482 / 100 / 2 ^ 63 : ℚ) := by
  obtain ⟨n, -, fr, hrz, hz0, hmod⟩ := quick10Red hx (hxa.le.trans (by norm_num))
  have hT0 := Mathri.Exp10.log10_pos
  have hL0 := Mathri.Real.log2_pos
  have hn : |n| ≤ 459966 := by
    obtain ⟨a, -⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at a; push_cast at a
    have hΛ : 587 / 10 ^ 6 ≤ Real.log 2 / (512 * Real.log 10) := by
      rw [le_div_iff₀ (by positivity)]
      have := (abs_le.1 ln10_abs).2
      norm_num at a this ⊢; linarith only [a, this]
    have h1 := abs_sub_abs_le_abs_sub (n * (Real.log 2 / (512 * Real.log 10))) (val x)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < Real.log 2 / (512 * Real.log 10))] at h1
    have h3 := mul_le_mul_of_nonneg_left hΛ (abs_nonneg (n : ℝ))
    have h2 : |(n : ℝ)| < 459967 := by
      norm_num at hz0 h3 ⊢; linarith only [h1, hz0, hxa, h3]
    rw [← Int.cast_abs] at h2
    have : |n| < 459967 := by exact_mod_cast h2
    omega
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨k, j, h, lam, m, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs _ n (by omega) (by omega) hmod
  have hk2 : k ≤ 999 := by omega
  change M1W
    (quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)))))
    (ker2QF quickW10
      (ExecFloat.Binary.fma (-(ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52) - d64 wSH52))
        (d64 wQL2L10) (ExecFloat.Binary.fma
          (-(ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52) - d64 wSH52)) (d64 wQL2H10) x))
      (quickTrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)))))) _ _
  set s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
  set r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2L10)
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) x)
  set v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  set z := val x - n * (Real.log 2 / (512 * Real.log 10)) with hzd
  have hz : |z * Real.log 10| ≤ 67691 / 10 ^ 8 := (pm hz0 ln10_abs).trans (by norm_num)
  have hr : |val r| ≤ 1 / 1000 := by
    have := abs_le_of_sub hrz; norm_num at this hz0 ⊢; linarith only [this, hz0]
  obtain ⟨f1, v1⟩ := of_decodes (w := quickW10.wC1) (q := 2592480341699211 / 1125899906842624)
    (by decide +kernel)
  push_cast at v1
  have v1 : val (d64 quickW10.wC1) = 2592480341699211 / 1125899906842624 := v1
  obtain ⟨gl, el, al⟩ := kerB_l (lam := quickTrF T v) (r := r) (c := d64 quickW10.wC1)
    (z := z * Real.log 10) ftr fr f1 (by rw [vtr]; exact hlam) hr
    (by rw [v1]; norm_num [abs_of_pos]) hz (by
      have hc : |val (d64 quickW10.wC1) - Real.log 10| ≤ 1 / 2 ^ 48 := by
        rw [v1]
        obtain ⟨a, b⟩ := Mathri.Exp10.ln10_mem
        unfold Mathri.Exp10.ln10Lo at a; unfold Mathri.Exp10.ln10Hi at b
        push_cast at a b
        rw [abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]
      rw [show val r * val (d64 quickW10.wC1) - z * Real.log 10 =
        val r * (val (d64 quickW10.wC1) - Real.log 10) + (val r - z) * Real.log 10 by ring]
      refine (abs_add_le _ _).trans ((add_le_add (pm hr hc) (pm hrz ln10_abs)).trans (by norm_num)))
  rw [vtr] at el
  obtain ⟨fq, hq⟩ := quick10Q_round fr gl hz0 hrz al
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := kerB_V hk h1 hlam hTj hz (by norm_num) (kerB_lam hlam hz el hq)
  have hX : (10 : ℝ) ^ val x = 2 ^ k * 2 ^ ((j : ℝ) / 512) * Real.exp (z * Real.log 10) := by
    have hxe : Real.log 10 * val x = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 + z * Real.log 10 := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [hzd, this]; field_simp; ring
    rw [Real.rpow_def_of_pos (by norm_num), hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq,
      Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
  have vt' : val (quickTF T v) = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, hqa, ?_⟩
  · rw [vt']; exact mul_pos hk (by linarith only [h1])
  · rw [vt']
    have : (2 : ℝ) ^ k ≤ 2 ^ (999 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    rw [show (2 : ℝ) ^ 1000 = 2 * 2 ^ (999 : ℤ) by norm_num]
    nlinarith only [this, h2, hk]
  · rw [vt', sub_add_cancel, hX]
    refine hV.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hk.le (by linarith only [h1])))
    push_cast; norm_num

end Mathri.Exp10m1
