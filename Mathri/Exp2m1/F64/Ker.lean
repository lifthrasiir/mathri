/-
The kernel of the fast paths of the binary64 `exp2m1` (`Mathri.Expm1.M1Ker`):

    s = x + SH;  r = x - (s - SH)           SH = 1.5·2^43: r = x - k/512 exactly, |r| ≤ 2^-10
    t, lam                                  2^(k/512) = t·(1 + lam), t with 42 bits, from the word of s
    P = fma(r², fma(r, C4, C3), fma(r, C2, C1))            the polynomial of `exp2_cr`'s first stage
    q = fma(r, P, fma(lam, r·C1, lam))

`t - 1` is exact and `t + t·q` within `3.66·2^-63·t` of `2^x`, with no axiom, for `|x| < 900`
(`ker2_ok`).
-/
module

public import Mathri.Exp2.F64.CR.Quick
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Expm1.F64.M1WideEnd
import Mathri.Exp2.F64.CR.QuickRed
import Mathri.Expm1.F64.Ker
import Mathri.Expm1.F64.KerB
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q ≈ 2^r - 1 + lam·2^r`. -/
def ker2QF (W : QuickWords) (r lam : Binary64) : Binary64 :=
  ExecFloat.Binary.fma r (quickPF W r) (ExecFloat.Binary.fma lam (r * d64 W.wC1) lam)

/-- The kernel as a program. -/
def ker2 (W : QuickWords) (T : List (BitVec 64)) : M1Ker where
  -- [q, P, r2, lam, t, i, v, r, s, x]
  Γ := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64]
  t := .succ (.succ (.succ (.succ .zero)))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k/512 + r, k an integer.") <|
    .note (.rem "k is in the low bits of s = x + 1.5*2^43. r is exact.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH43))
    -- r: [r, s, x]
    (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
    -- v: [v, r, s, x]
    (.let_ "v" (.bits64 (v# 1))
      (quickTabIR T
        -- r2: [r2, lam, t, i, v, r, s, x]
        (.note (.rem "\nq = r*P(r) + tr*2^r, with r*P(r) = 2^r - 1.") <|
          .note (.rem "2^x - 1 = (t - 1) + t*q.") <|
          .let_ "r2" (.mul64 (v# 4) (v# 4))
        -- P: [P, r2, lam, t, i, v, r, s, x]
        (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 W.wC4) (.f64 W.wC3))
            (.fma64 (v# 5) (.f64 W.wC2) (.f64 W.wC1)))
        -- q: [q, P, r2, lam, t, i, v, r, s, x]
        (.let_ "q" (.fma64 (v# 6) (v# 0) (.fma64 (v# 2) (.mul64 (v# 6) (.f64 W.wC1)) (v# 2))) c))))))
  env := fun x =>
    let s := x + d64 wSH43
    let r := x - (s - d64 wSH43)
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (ker2QF W r (quickTrF T v)) (.cons (quickPF W r) (.cons (r * r) (.cons (quickTrF T v)
      (.cons (quickTF T v) (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons r (.cons s
        (.cons x .nil)))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

private theorem hz2 {r : ℝ} (hr : |r| ≤ 1 / 1024) : |r * Real.log 2| ≤ 67691 / 10 ^ 8 := by
  have hl1 : |Real.log 2| ≤ 6931472 / 10000000 := by
    rw [abs_of_pos Mathri.Real.log2_pos]
    have := Real.log_two_lt_d9; linarith only [this]
  exact (pm hr hl1).trans (by norm_num)

/-- **The kernel keeps `M1W`** on `|x| < 900`. -/
theorem ker2_ok {W : QuickWords} {T0 T : List (BitVec 64)}
    (hI : QuickInst W T0 (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
      (7998985218462123 / 144115188075855872) (5544473941134967 / 576460752303423488))
    (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| < 900) :
    M1W ((ker2 W T).T x) ((ker2 W T).Q x) ((2 : ℝ) ^ val x - 1) (366 / 100 / 2 ^ 63 : ℚ) := by
  obtain ⟨n, -, -, hrf, hrv, hnX, hmod⟩ := quickRed hx (hxa.trans (by norm_num))
  have hn : |n| ≤ 460800 := by
    have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) / 512) (val x)
    rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at h1
    have h2 : |(n : ℝ)| < 460801 := by linarith only [h1, hnX, hxa]
    rw [← Int.cast_abs] at h2
    have : |n| < 460801 := by exact_mod_cast h2
    omega
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨k, j, h, lam, m, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs _ n (by omega) (by omega) hmod
  have hk2 : k ≤ 999 := by omega
  change M1W (quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH43))))
    (ker2QF W (x - (x + d64 wSH43 - d64 wSH43))
      (quickTrF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH43))))) _ _
  set r := x - (x + d64 wSH43 - d64 wSH43)
  set v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH43))
  have hr : |val r| ≤ 1 / 1024 := by rw [hrv]; exact hnX
  have hz := hz2 hr
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨f1, v1⟩ := of_decodes hdec.1.1.1
  push_cast at v1
  obtain ⟨gl, el, al⟩ := kerB_l (lam := quickTrF T v) (r := r) (c := d64 W.wC1)
    (z := val r * Real.log 2) ftr hrf f1 (by rw [vtr]; exact hlam) (hr.trans (by norm_num))
    (by rw [show val (d64 W.wC1) = _ from v1]; norm_num [abs_of_pos]) hz (by
      have hc : |val (d64 W.wC1) - Real.log 2| ≤ 1 / 2 ^ 50 := by
        rw [show val (d64 W.wC1) = _ from v1]
        obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
        unfold Mathri.Real.ln2Lo at a; unfold Mathri.Real.ln2Hi at b
        push_cast at a b
        rw [abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]
      rw [show val r * val (d64 W.wC1) - val r * Real.log 2 =
        val r * (val (d64 W.wC1) - Real.log 2) by ring]
      exact (pm hr hc).trans (by norm_num))
  rw [vtr] at el
  obtain ⟨fq, hq⟩ := quickQ_round hI hrf hr gl al
  rw [Mathri.Real.two_rpow_eq] at hq
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := kerB_V hk h1 hlam hTj hz (by norm_num) (kerB_lam hlam hz el hq)
  have hX : (2 : ℝ) ^ val x = 2 ^ k * 2 ^ ((j : ℝ) / 512) * Real.exp (val r * Real.log 2) := by
    have hxe : val x = (k : ℝ) + (j : ℝ) / 512 + val r := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [hrv, this]; ring
    rw [hxe, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int,
      Mathri.Real.two_rpow_eq (val r)]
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

end Mathri.Exp2m1
