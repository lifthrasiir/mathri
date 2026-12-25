/-
The kernel of the fast paths of the binary64 `expm1` (`Mathri.Expm1.M1Ker`):

    s = fma(x, INV, SH);  k = s - SH        INV ≈ 512/log 2, SH = 1.5·2^52
    r = fma(-k, L2L, fma(-k, L2H, x))       x - k·log 2/512, |r| ≤ 2^-10.52 (`Mathri.Exp.quickERed`)
    t, lam                                  2^(k/512) = t·(1 + lam), t with 42 bits, from the word of s
    q = fma(r², fma(r, fma(r, C4, C3), 1/2), r + fma(lam, r, lam))

`t + t·q` is within `3.43·2^-63·t` of `e^x` (`quickMTQ_core`), with no axiom, for `|x| < 620` (`kerE_okW`),
and `t - 1` exact for `|x| < 8` (`quickM_grid`, `kerE_ok`).
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Expm1.F64.M1End
public import Mathri.Expm1.F64.M1WideEnd
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp.F64.Red
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q ≈ e^r - 1 + lam·e^r`. -/
def quickMQF (r lam : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * r)
    (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)) (d64 wQC2))
    (r + ExecFloat.Binary.fma lam r lam)

/-- The kernel: `t` and `q` with `t - 1 + t·q ≈ e^x - 1`. -/
def quickMTQ (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
  let k := s - d64 wSH52
  let r := ExecFloat.Binary.fma (-k) (d64 wQL2L) (ExecFloat.Binary.fma (-k) (d64 wQL2H) x)
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  (quickTF T v, quickMQF r (quickTrF T v))

/-- The kernel as a program. -/
def kerE (T : List (BitVec 64)) : M1Ker where
  -- [q, r2, lam, t, i, v, r, k, s, x]
  Γ := [.f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ (.succ .zero))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k*log(2)/512 + r, k an integer (log(2)/512 in two parts).") <|
    .note (.rem "k is in the low bits of s = x*512/log 2 + 1.5*2^52.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- r: [r, k, s, x]
    (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
    -- v: [v, r, k, s, x]
    (.let_ "v" (.bits64 (v# 2))
      (quickTabIR T
        -- r2: [r2, lam, t, i, v, r, k, s, x]
        (.note (.rem "\nq = e^r - 1 + tr*e^r, so that e^x - 1 = (t - 1) + t*q.") <|
          .let_ "r2" (.mul64 (v# 4) (v# 4))
        -- q: [q, r2, lam, t, i, v, r, k, s, x]
        (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 5) (.fma64 (v# 5) (.f64 wQC4) (.f64 wQC3)) (.f64 wQC2))
            (.add64 (v# 5) (.fma64 (v# 1) (v# 5) (v# 1)))) c))))))
  env := fun x =>
    let s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
    let k := s - d64 wSH52
    let r := ExecFloat.Binary.fma (-k) (d64 wQL2L) (ExecFloat.Binary.fma (-k) (d64 wQL2H) x)
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (quickMQF r (quickTrF T v)) (.cons (r * r) (.cons (quickTrF T v) (.cons (quickTF T v)
      (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons r (.cons k (.cons s (.cons x .nil)))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

theorem kerE_TQ (T : List (BitVec 64)) (x : Binary64) :
    ((kerE T).T x, (kerE T).Q x) = quickMTQ T x := rfl

private theorem quickMP_real {r z a p : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8)
    (hrz : |r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hr : |r| ≤ 6770 / 10 ^ 7)
    (ea : |a - (r * rC4 + rC3)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200)
    (ep : |p - (r * a + 1 / 2)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200) :
    |p - (1 / 2 + z * (rC3 + z * rC4))| ≤ 3 / 2 ^ 54 := by
  have c3 : |rC3| ≤ 1 / 5 := by unfold rC3; norm_num [abs_le]
  have c4 : |rC4| ≤ 1 / 20 := by unfold rC4; norm_num [abs_le]
  have hD : |r * rC4 + rC3 + z * rC4| ≤ 6770 / 10 ^ 7 * (1 / 20) + 1 / 5 + 67691 / 10 ^ 8 * (1 / 20) :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (pm hr c4) c3)) (pm hz c4))
  have m1 := pm hr ea
  have m2 := pm hrz hD
  have e : p - (1 / 2 + z * (rC3 + z * rC4)) = (p - (r * a + 1 / 2)) + r * (a - (r * rC4 + rC3)) +
      (r - z) * (r * rC4 + rC3 + z * rC4) := by ring
  rw [e]
  have a1 := abs_add_le ((p - (r * a + 1 / 2)) + r * (a - (r * rC4 + rC3)))
    ((r - z) * (r * rC4 + rC3 + z * rC4))
  have a2 := abs_add_le (p - (r * a + 1 / 2)) (r * (a - (r * rC4 + rC3)))
  linarith only [a1, a2, ep, m1, m2]

private theorem quickMQ_round {r lam : Binary64} {z : ℝ} (fr : Fin64 r) (fl : Fin64 lam)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97)
    (hlam : |val lam| ≤ 1 / 2 ^ 42) :
    Fin64 (quickMQF r lam) ∧ |val (quickMQF r lam) -
      (Real.exp z - 1 + val lam * (1 + (Real.exp z - 1)))| ≤ 3425 / 1000 / 2 ^ 63 := by
  obtain ⟨f2, v2, f3, v3, f4, v4⟩ := wQC_spec
  have hr : |val r| ≤ 6770 / 10 ^ 7 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 1 / 5 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 1 / 20 := by rw [v4]; norm_num [abs_le]
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨ga, -, aa⟩ := rn_fma fr f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gp, -, ap⟩ := rn_fma fr ga f2 hr aa b2 (by norm_num)
  obtain ⟨gl, -, al⟩ := rn_fma fl fr fl hlam hr hlam (by norm_num)
  obtain ⟨gs, -, as⟩ := rn_add fr gl hr al (by norm_num)
  obtain ⟨gq, -, -⟩ := rn_fma gw gp gs aw ap as (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hA : |val r * val (d64 wQC4) + val (d64 wQC3)| ≤ 1 / 2 ^ 1 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr b4) b3).trans (by norm_num))
  have ea := rnd_lt 1 (by norm_num) hA
  rw [← fma_val ga] at ea
  set a := ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)
  have ha : |val a| ≤ 3 / 5 := by
    have := abs_le_of_sub ea; norm_num at this hA ⊢; linarith only [this, hA]
  have hP : |val r * val a + val (d64 wQC2)| ≤ 502 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr ha) b2).trans (by norm_num))
  have ep := rnd_lt 0 (by norm_num) (hP.trans (by norm_num))
  rw [← fma_val gp] at ep
  set p := ExecFloat.Binary.fma r a (d64 wQC2)
  have hp : |val p| ≤ 503 / 1000 := by
    have := abs_le_of_sub ep; norm_num at this hP ⊢; linarith only [this, hP]
  have hL : |val lam * val r + val lam| ≤ 1 / 2 ^ 41 :=
    (abs_add_le _ _).trans ((add_le_add (pm hlam hr) hlam).trans (by norm_num))
  have el := rnd_lt 41 (by norm_num) hL
  rw [← fma_val gl] at el
  set l := ExecFloat.Binary.fma lam r lam
  have hl : |val l| ≤ 1 / 2 ^ 40 := by
    have := abs_le_of_sub el; norm_num at this hL ⊢; linarith only [this, hL]
  have hs0 : |val r + val l| ≤ 6771 / 10 ^ 7 :=
    (abs_add_le _ _).trans ((add_le_add hr hl).trans (by norm_num))
  have es := rnd_lt 10 (by norm_num) (hs0.trans (by norm_num))
  rw [← add_val gs] at es
  have hs : |val (r + l)| ≤ 6772 / 10 ^ 7 := by
    have := abs_le_of_sub es; norm_num at this hs0 ⊢; linarith only [this, hs0]
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  have hQ : |val (r * r) * val p + val (r + l)| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw hp) hs).trans (by norm_num))
  have eq := rnd_lt 10 (by norm_num) hQ
  rw [← fma_val gq] at eq
  refine ⟨gq, ?_⟩
  rw [v4, v3] at ea; rw [v2] at ep
  refine quickHQ_real hz hrz hlam ew (quickMP_real hz hrz hr ea ep) hp ?_ es eq
  rw [show val lam * (1 + val r) = val lam * val r + val lam by ring]
  exact el.trans (by norm_num)

/-- `t - 1` is a binary64 value: `t = 2^k·h`, `h` with 42 bits, `-12 ≤ k ≤ 11`. -/
theorem quickM_grid {h : ℝ} {m k : ℤ} (hm : h = m / 2 ^ 41) (h1 : 1 ≤ h)
    (h2 : h ≤ 1998 / 1000) (hk1 : -12 ≤ k) (hk2 : k ≤ 11) : OnGrid (h * 2 ^ k - 1) := by
  have hk := two_zpow_pos k
  rcases le_or_gt 0 k with h0 | h0
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have e : h * 2 ^ (i : ℤ) - 1 = ((m * 2 ^ i - 2 ^ 41 : ℤ) : ℝ) * (1 / 2 ^ 41) := by
      rw [hm, zpow_natCast]; push_cast; ring
    have h11 : (2 : ℝ) ^ (i : ℤ) ≤ 2 ^ (11 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    rw [show (2 : ℝ) ^ (11 : ℤ) = 2048 by norm_num] at h11
    have h10 : (1 : ℝ) ≤ 2 ^ (i : ℤ) := one_le_zpow₀ (by norm_num) h0
    have b1 : h * 2 ^ (i : ℤ) - 1 < 4096 := by nlinarith only [h11, h2, hk]
    have b2 : 0 ≤ h * 2 ^ (i : ℤ) - 1 := by nlinarith only [h10, h1]
    rw [e] at b1 b2 ⊢
    generalize m * 2 ^ i - 2 ^ 41 = N at b1 b2 ⊢
    rw [show (1 / 2 ^ 41 : ℝ) = 2 ^ (-41 : ℤ) by norm_num]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have c1 : (N : ℝ) < 2 ^ 53 := by norm_num at b1 ⊢; linarith only [b1]
    have c2 : (0 : ℝ) ≤ N := by norm_num at b2 ⊢; linarith only [b2]
    rw [abs_of_nonneg (by exact_mod_cast c2)]; exact_mod_cast c1
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 12 by omega)
    have hz : (2 : ℝ) ^ k = 2 ^ i / 2 ^ 12 := by
      rw [show k = (i : ℤ) - 12 by omega, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
    have e : h * 2 ^ k - 1 = ((m * 2 ^ i - 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by
      rw [hm, hz]; push_cast; ring
    have hk1' : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at hk1'
    have b1 : h * 2 ^ k - 1 < 0 := by nlinarith only [hk1', h2, hk]
    have b2 : -1 < h * 2 ^ k - 1 := by nlinarith only [h1, hk]
    rw [e] at b1 b2 ⊢
    generalize m * 2 ^ i - 2 ^ 53 = N at b1 b2 ⊢
    rw [show (1 / 2 ^ 53 : ℝ) = 2 ^ (-53 : ℤ) by norm_num]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have c1 : (N : ℝ) < 0 := by linarith only [b1]
    have c2 : (-(2 ^ 53) : ℝ) < N := by linarith only [b2]
    have c1' : N < 0 := by exact_mod_cast c1
    have c2' : -(2 ^ 53) < N := by exact_mod_cast c2
    rw [abs_lt]; constructor <;> omega

/-- The kernel on `|x| < B`, for a bound `N` on `n = round(x·512/log 2)`: `t = 2^k·h`, `h` with 42 bits. -/
private theorem quickMTQ_core {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) {B : ℝ} {N : ℤ} (hxa : |val x| < B)
    (hB : B ≤ 620) (hN : B + 67691 / 10 ^ 8 < (N + 1) * (693147 / 10 ^ 6 / 512)) (hN2 : N ≤ 511999) :
    ∃ (k m : ℤ) (h : ℝ), h = m / 2 ^ 41 ∧ 1 ≤ h ∧ h ≤ 1998 / 1000 ∧ -N ≤ 512 * k + 511 ∧ 512 * k ≤ N ∧
      Fin64 (quickMTQ T x).1 ∧ Fin64 (quickMTQ T x).2 ∧ val (quickMTQ T x).1 = h * 2 ^ k ∧
      |val (quickMTQ T x).2| ≤ 679 / 10 ^ 6 ∧
      |val (quickMTQ T x).1 * val (quickMTQ T x).2 + val (quickMTQ T x).1 - Real.exp (val x)| ≤
        343 / 100 / 2 ^ 63 * val (quickMTQ T x).1 := by
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨n, -, fr, hrz, hz, hmod⟩ := quickERed (b := 0) hx (hxa.le.trans hB) fS
    (by rw [vS]; norm_num) (by norm_num)
  rw [add_zero] at hmod
  obtain ⟨n1, n2⟩ := abs_le.1 (quickN (N := N) hxa.le hz hN)
  obtain ⟨k, j, h, lam, m, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs _ n (by omega) (by omega) hmod
  unfold quickMTQ
  dsimp only
  set s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
  set r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2L)
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H) x)
  set v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  obtain ⟨fq, hq⟩ := quickMQ_round fr ftr hz hrz (by rw [vtr]; exact hlam)
  rw [vtr] at hq
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := quickHV_err hk h1 hlam hTj hz hq
  have vt' : val (quickTF T v) = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨k, m, h, hm, h1, h2, by omega, by omega, ft, fq, vt, hqa, ?_⟩
  rw [vt', quickExp rfl hnk]; exact hV

/-- **The kernel keeps `M1OK`** on `|x| < 8`. -/
theorem kerE_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 8) :
    M1OK ((kerE T).T x) ((kerE T).Q x) (Real.exp (val x) - 1) (343 / 100 / 2 ^ 63 : ℚ) := by
  obtain ⟨k, m, h, hm, h1, h2, n1, n2, ft, fq, vt, hq, hV⟩ :=
    quickMTQ_core hT hs hx (N := 5910) hxa (by norm_num) (by norm_num) (by norm_num)
  have hk := two_zpow_pos k
  have hk1 : -12 ≤ k := by omega
  have hk2 : k ≤ 11 := by omega
  refine ⟨ft, fq, ?_, ?_, ?_, hq, by rw [sub_add_cancel]; push_cast; exact hV⟩
  · change _ ≤ val (quickMTQ T x).1
    rw [vt]
    have : (2 : ℝ) ^ (-12 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
    norm_num at this ⊢; nlinarith only [this, h1, hk]
  · change val (quickMTQ T x).1 ≤ _
    rw [vt]
    have : (2 : ℝ) ^ k ≤ 2 ^ (11 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    norm_num at this ⊢; nlinarith only [this, h2, hk]
  · change OnGrid (val (quickMTQ T x).1 - 1)
    rw [vt]; exact quickM_grid hm h1 h2 hk1 hk2

/-- **The kernel keeps `M1W`** on `|x| < 620`. -/
theorem kerE_okW {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 620) :
    M1W ((kerE T).T x) ((kerE T).Q x) (Real.exp (val x) - 1) (343 / 100 / 2 ^ 63 : ℚ) := by
  obtain ⟨k, m, h, -, h1, h2, n1, n2, ft, fq, vt, hq, hV⟩ :=
    quickMTQ_core hT hs hx (N := 457970) hxa (by norm_num) (by norm_num) (by norm_num)
  have hk := two_zpow_pos k
  refine ⟨ft, fq, ?_, ?_, hq, by rw [sub_add_cancel]; push_cast; exact hV⟩
  · change 0 < val (quickMTQ T x).1
    rw [vt]; exact mul_pos (by linarith only [h1]) hk
  · change val (quickMTQ T x).1 ≤ _
    rw [vt]
    have : (2 : ℝ) ^ k ≤ 2 ^ (999 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ 1000 = 2 * 2 ^ (999 : ℤ) by norm_num]
    nlinarith only [this, h2, hk]

end Mathri.Expm1
