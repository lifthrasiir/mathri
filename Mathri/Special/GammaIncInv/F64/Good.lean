/-
**From the parts to the residual**: a factor `p + q` near `M` and an exponent near `W`, where `P` or `Q` is `M·exp(-W)`, give a residual that keeps
`RGood` (`logRT_good`).
-/
module

public import Mathri.Special.GammaIncInv.F64.LogR
public import Mathri.Special.GammaIncInv.F64.Res
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open Mathri.Special.GammaInc.F64 (Tabs)

set_option exponentiation.threshold 2000

/-- A relative error under the logarithm. -/
theorem log_rel {M F δ : ℝ} (M0 : 0 < M) (h : |F - M| ≤ δ * M) (h1 : δ ≤ 1 / 2 ^ 20) : 0 < F ∧ |Real.log (F / M)| ≤ 1001 / 1000 * δ := by
  have a := abs_le.1 h
  have δM := mul_le_mul_of_nonneg_right h1 M0.le
  have δ0 : 0 ≤ δ := by have := (abs_nonneg _).trans h; exact nonneg_of_mul_nonneg_left this M0
  have F0 : 0 < F := by linarith only [a.1, δM, M0]
  refine ⟨F0, ?_⟩
  have r0 := div_pos F0 M0
  have u := Real.log_le_sub_one_of_pos r0
  have l := Real.one_sub_inv_le_log_of_pos r0
  have e1 : F / M - 1 ≤ δ := by rw [div_sub_one M0.ne', div_le_iff₀ M0]; exact a.2
  have e2 : -(1001 / 1000 * δ) ≤ 1 - (F / M)⁻¹ := by
    rw [inv_div, one_sub_div F0.ne', le_div_iff₀ F0]
    have k := mul_le_mul_of_nonneg_left (by linarith only [a.1, δM, M0] : 1000 / 1001 * M ≤ F) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1001 / 1000) δ0)
    linarith only [k, a.1]
  rw [abs_le]
  exact ⟨by linarith only [l, e2], by linarith only [u, e1, δ0]⟩

/-- **The residual keeps its promise.** -/
theorem logRT_good (f : Bool) {T : Tabs} (h : T.LogOk) {c : Bool} {a x v M W δ εE εv : ℝ} {E El p q vh vl g : Binary64}
    (fE : Fin64 E) (fEl : Fin64 El) (fp : Fin64 p) (fq : Fin64 q) (fh : Fin64 vh) (fl : Fin64 vl) (hpq : |val q| ≤ |val p|) (P1 : |val p| ≤ 2 ^ 100)
    (v0 : 1 / 2 ^ 1074 ≤ val vh) (v1 : val vh ≤ 4) (vl1 : |val vl| ≤ 101 / 100 / 2 ^ 53 * val vh) (vl0 : val vh < 1 / 2 ^ 460 → val vl = 0)
    (hF : pqR c a x = M * Real.exp (-W)) (M0 : 1 / 2 ^ 479 ≤ M) (M1 : M ≤ 4) (W0 : 0 ≤ W) (W1 : W ≤ 800)
    (hM : |val p + val q - M| ≤ δ * M) (δ1 : δ ≤ 1 / 2 ^ 49) (hE : |val E + val El - W| ≤ εE) (E1 : εE ≤ 1 / 2 ^ 50) (hEl : |val El| ≤ 1 / 2 ^ 52 * W)
    (vp : 0 < v) (hv : |Real.log ((val vh + val vl) / v)| ≤ εv) (εv1 : εv ≤ 1 / 2 ^ 60) (S1 : 1 / 2 ^ 800 ≤ |slp c a x|)
    (tot : 1001 / 1000 * δ + εE + εv + 1 / 2 ^ 67 ≤ 286 / 100 / 2 ^ 53 * |slp c a x| ∨
      W ≤ 1 / 32 ∧ 1001 / 1000 * δ + εE + εv + (11 / 10 / 2 ^ 62 * W ^ 2 + 1 / 2 ^ 95 * W + 1 / 2 ^ 97) ≤ 286 / 100 / 2 ^ 53 * |slp c a x|)
    (hS : scS a x (slp c a x) ≤ 2 ^ 28 ∨ scS a x (slp c a x) ≤ 2 ^ 24 * |slp c a x|) (fg : Fin64 g) (eg : |val g - slp c a x| ≤ 1 / 2 ^ 46 * |slp c a x|) :
    RGood c a x v (logRT f T E El p q vh vl) g := by
  have Mp : 0 < M := lt_of_lt_of_le (by positivity) M0
  obtain ⟨Fp, hl⟩ := log_rel Mp hM (δ1.trans (by norm_num))
  have am := abs_le.1 hM
  have δM := mul_le_mul_of_nonneg_right δ1 Mp.le
  have El2 : |val El| ≤ 1 / 2 ^ 42 := hEl.trans (by linarith only [W1, (by norm_num : (1 : ℝ) / 2 ^ 52 * 800 ≤ 1 / 2 ^ 42)])
  have E2 : |val E| ≤ 801 := by
    have k := abs_add_three (val E + val El - W) W (-val El)
    rw [show val E + val El - W + W + -val El = val E by ring, abs_neg, abs_of_nonneg W0] at k
    linarith only [k, hE, E1, W1, El2, (by norm_num : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 42 ≤ 1)]
  obtain ⟨r1, r2, r3, r4⟩ := logRT_near f h (L := Real.log ((val vh + val vl) / (val p + val q))) fE fEl fp fq fh fl hpq
    (by linarith only [am.1, δM, M0, Mp, (by norm_num : (1 : ℝ) / 2 ^ 480 * 2 = 1 / 2 ^ 479)]) (by linarith only [am.2, δM, M1, Mp]) P1 v0 v1 vl1 vl0
    (E2.trans (by norm_num)) (El2.trans (by norm_num)) rfl
  have vhp : 0 < val vh := lt_of_lt_of_le (by positivity) v0
  have Vp : 0 < val vh + val vl := by have := (abs_le.1 vl1).1; linarith only [this, vhp]
  set L := resL c a x v with hL
  set L' := Real.log ((val vh + val vl) / (val p + val q)) with hL'
  have eL : L' = L - W + Real.log ((val vh + val vl) / v) - Real.log ((val p + val q) / M) := by
    rw [hL, hL']; unfold resL
    rw [hF, Real.log_div Vp.ne' Fp.ne', Real.log_div vp.ne' (mul_pos Mp (Real.exp_pos _)).ne', Real.log_mul Mp.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div Vp.ne' vp.ne', Real.log_div Fp.ne' Mp.ne']; ring
  have ev0 := (abs_nonneg _).trans hv
  have δ0 : 0 ≤ δ := by have := (abs_nonneg _).trans hl; linarith only [this]
  have eE0 := (abs_nonneg _).trans hE
  generalize logRT f T E El p q vh vl = R at *
  -- the sum of the three errors
  set η := 1001 / 1000 * δ + εE + εv with hη
  have η1 : η ≤ 1 / 2 ^ 48 - 1 / 2 ^ 60 := by linarith only [hη, δ1, E1, εv1]
  have η0 : 0 ≤ η := by linarith only [hη, δ0, eE0, ev0]
  have s1 : |val E + val El + L' - L| ≤ η := by
    have k := abs_add_three (val E + val El - W) (Real.log ((val vh + val vl) / v)) (-Real.log ((val p + val q) / M))
    rw [abs_neg, show val E + val El - W + Real.log ((val vh + val vl) / v) + -Real.log ((val p + val q) / M) = val E + val El + L' - L by rw [eL]; ring] at k
    linarith only [k, hE, hv, hl, hη]
  have s2 : |val E + val El + L'| ≤ |L| + η := by have := abs_sub_abs_le_abs_sub (val E + val El + L') L; linarith only [this, s1]
  have s3 : |val R - L| ≤ |val R - (val E + val El + L')| + η := by
    have := abs_add_le (val R - (val E + val El + L')) (val E + val El + L' - L); rw [sub_add_sub_cancel] at this; linarith only [this, s1]
  have L0 := abs_nonneg L
  have e1 : |val R - L| ≤ η + 1 / 2 ^ 67 + 1 / 2 ^ 51 * |L| := by
    linarith only [s3, r3, s2, L0, η1, El2, (by norm_num : (11 : ℝ) / 10 / 2 ^ 68 + 102 / 100 / 2 ^ 53 * (1 / 2 ^ 48) + 4 / 2 ^ 53 * (1 / 2 ^ 42) ≤ 1 / 2 ^ 67)]
  have L'W : |L'| ≤ |L| + W + η := by
    have k := abs_sub (val E + val El + L') (val E + val El); rw [add_sub_cancel_left] at k
    have k2 := abs_add_le (val E + val El - W) W; rw [sub_add_cancel, abs_of_nonneg W0] at k2
    have k3 := abs_add_le (L - W) (Real.log ((val vh + val vl) / v) - Real.log ((val p + val q) / M))
    rw [show L - W + (Real.log ((val vh + val vl) / v) - Real.log ((val p + val q) / M)) = L' by rw [eL]; ring] at k3
    have k4 := abs_sub L W; rw [abs_of_nonneg W0] at k4
    have k5 := abs_sub (Real.log ((val vh + val vl) / v)) (Real.log ((val p + val q) / M))
    linarith only [k3, k4, k5, hv, hl, hη, eE0]
  set G := slp c a x with hG
  -- the bound by the slope
  have key : |val R - L| ≤ 287 / 100 / 2 ^ 53 * |G| + 1 / 2 ^ 50 * |L| := by
    have G0 := abs_nonneg G
    rcases tot with t | ⟨w1, t⟩
    · linarith only [e1, t, L0, G0]
    · rcases le_or_gt |L| (1 / 16) with l | l
      · have m1 := r4 (by linarith only [L'W, l, w1, η1, (by norm_num : (1 : ℝ) / 2 ^ 48 ≤ 1 / 32)])
        have sq : L' ^ 2 ≤ 102 / 100 * W ^ 2 + 20 * |L| + 1 / 2 ^ 40 * W + 1 / 2 ^ 90 := by
          have k := pow_le_pow_left₀ (abs_nonneg _) L'W 2
          rw [sq_abs] at k
          have n1 : |L| * |L| ≤ 1 / 16 * |L| := mul_le_mul_of_nonneg_right l L0
          have n2 : W * |L| ≤ 1 / 32 * |L| := mul_le_mul_of_nonneg_right w1 L0
          have n3 : η * |L| ≤ 1 * |L| := mul_le_mul_of_nonneg_right (by linarith only [η1]) L0
          have n4 : η * W ≤ 1 / 2 ^ 48 * W := mul_le_mul_of_nonneg_right (by linarith only [η1]) W0
          have n5 : η * η ≤ 1 / 2 ^ 48 * (1 / 2 ^ 48) := mul_le_mul (by linarith only [η1]) (by linarith only [η1]) η0 (by positivity)
          have n6 := mul_nonneg W0 W0
          linarith only [k, n1, n2, n3, n4, n5, n6, L0, W0]
        have Ew : |val El| ≤ 1 / 2 ^ 52 * W := hEl
        have w2 := sq_nonneg W
        linarith only [s3, m1, s2, sq, Ew, t, L0, W0, L'W, η0, w2, G0]
      · have : 11 / 10 / 2 ^ 68 + 102 / 100 / 2 ^ 53 * (1 / 2 ^ 48) + 4 / 2 ^ 53 * (1 / 2 ^ 42) ≤ 1 / 2 ^ 60 * (1 / 16 : ℝ) := by norm_num
        have w2 := mul_nonneg W0 W0
        rw [sq] at t
        linarith only [s3, r3, s2, l, this, t, η1, El2, w2, W0, G0]
  refine ⟨r1, fg, key, ?_, eg, S1, ?_⟩
  · have S0 : 0 ≤ scS a x G := (Real.sqrt_nonneg _).trans (le_max_right _ _)
    have G0 := abs_nonneg G
    have LS := mul_nonneg L0 S0
    rcases hS with k | k
    · have m := mul_le_mul_of_nonneg_right key S0
      have m2 := mul_le_mul_of_nonneg_left k G0
      linarith only [m, m2, G0]
    · have m := mul_le_mul_of_nonneg_right e1 S0
      have m2 := mul_le_mul_of_nonneg_right (by linarith only [η1, (by norm_num : (1 : ℝ) / 2 ^ 67 ≤ 1 / 2 ^ 60)] : η + 1 / 2 ^ 67 ≤ 1 / 2 ^ 48) S0
      linarith only [m, m2, k, LS, G0]
  · have k := abs_add_three (val E + val El + L' - L) (-(val E + val El)) (-L')
    rw [show val E + val El + L' - L + -(val E + val El) + -L' = -L by ring, abs_neg, abs_neg, abs_neg] at k
    have k2 := abs_add_le (val E) (val El)
    linarith only [k, k2, s1, r2, E2, El2, η1, (by norm_num : (801 : ℝ) + 801 + 1 / 2 ^ 42 + 1 / 2 ^ 48 ≤ 2 ^ 19)]

end Mathri.Special.GammaIncInv.F64
