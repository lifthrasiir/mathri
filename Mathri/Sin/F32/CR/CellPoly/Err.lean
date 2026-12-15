/-
The error of the CellPoly `sinf` and `cosf` against `sin(πU)`, `U` the exact reduced argument, on
reals (docs/cellpoly.md):

* `scp_red_rel`: the reduction's error, `|sin(πu) - sin(πU)| ≤ 5·2^-52·|sin(πU)|`, from
  `|u - U| ≤ (3·2^-52 + 2^-68)·|U| + 2^-88` (`scpRedM_spec`, `scpPHM_spec`), `|U| ≤ 0.50391` and
  `π|U| ≥ 2^-30` (binary32 values lie at least `2^-30` from the zeros of `sin` and `cos` but `0`);
* `scp_total`: with the polynomial's relative error `d` and the kernel's `k`, the result lies within
  `(r + (d + k)(1 + r)/(1 - d))·|sin(πU)| + t` of `sin(πU)`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Sin

open Real

/-- Jordan's inequality on `[0, 0.50391]`, for `sin(πU)`. -/
theorem scp_sin_lower {U : ℝ} (hU : |U| ≤ 50391 / 100000) :
    49 / 25 * |U| ≤ |sin (π * U)| ∧ π * |U| ≤ 8 / 5 * |sin (π * U)| := by
  have hp := pi_gt_three
  have hp2 := pi_lt_d2
  wlog h0 : 0 ≤ U generalizing U
  · have := this (U := -U) (by rwa [abs_neg]) (by linarith only [h0])
    rwa [abs_neg, mul_neg, sin_neg, abs_neg] at this
  rw [abs_of_nonneg h0] at hU ⊢
  by_cases h1 : U ≤ 1 / 2
  · have hj := mul_le_sin (x := π * U) (by positivity) (by nlinarith)
    have e : 2 / π * (π * U) = 2 * U := by field_simp
    rw [e] at hj
    have hs : 0 ≤ sin (π * U) := by linarith only [h0, hj]
    rw [abs_of_nonneg hs]
    constructor
    · linarith only [hj, hs]
    · nlinarith
  · push Not at h1
    have e : sin (π * U) = sin (π * (1 - U)) := by
      rw [show π * (1 - U) = π - π * U by ring, sin_pi_sub]
    have hj := mul_le_sin (x := π * (1 - U)) (by nlinarith) (by nlinarith)
    have e2 : 2 / π * (π * (1 - U)) = 2 * (1 - U) := by field_simp
    rw [e2] at hj
    rw [e, abs_of_nonneg (by linarith only [hU, hj])]
    constructor
    · nlinarith
    · nlinarith

/-- **The reduction's error**, relative to `sin(πU)`. -/
theorem scp_red_rel {u U : ℝ} (hU : |U| ≤ 50391 / 100000) (hlo : 1 / 2 ^ 30 ≤ π * |U|)
    (hu : |u - U| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * |U| + 1 / 2 ^ 88) :
    |sin (π * u) - sin (π * U)| ≤ 5 / 2 ^ 52 * |sin (π * U)| := by
  obtain ⟨-, h2⟩ := scp_sin_lower hU
  have hp2 := pi_lt_d2
  have k := abs_sin_sub_sin_le (π * u) (π * U)
  rw [← mul_sub, abs_mul, abs_of_pos pi_pos] at k
  have k2 : π * |u - U| ≤ π * ((3 / 2 ^ 52 + 1 / 2 ^ 68) * |U| + 1 / 2 ^ 88) :=
    mul_le_mul_of_nonneg_left hu pi_pos.le
  have e : π * ((3 / 2 ^ 52 + 1 / 2 ^ 68) * |U| + 1 / 2 ^ 88) =
      (3 / 2 ^ 52 + 1 / 2 ^ 68) * (π * |U|) + π * (1 / 2 ^ 88) := by ring
  rw [e] at k2
  -- π·2^-88 ≤ 2^-58·π·(π|U|) ≤ 2^-56·(π|U|)
  have k3 : π * (1 / 2 ^ 88) ≤ 1 / 2 ^ 56 * (π * |U|) := by
    have h4 : π * (1 / 2 ^ 88) ≤ 4 * (1 / 2 ^ 88) :=
      mul_le_mul_of_nonneg_right pi_lt_four.le (by norm_num)
    have h5 : 4 * (1 / 2 ^ 88 : ℝ) = 1 / 2 ^ 56 * (1 / 2 ^ 30) := by norm_num
    have h6 : 1 / 2 ^ 56 * (1 / 2 ^ 30) ≤ 1 / 2 ^ 56 * (π * |U|) :=
      mul_le_mul_of_nonneg_left hlo (by norm_num)
    linarith only [h4, h5, h6]
  have k4 : (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 56) * (π * |U|) ≤
      (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 56) * (8 / 5 * |sin (π * U)|) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have k5 : (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 56 : ℝ) * (8 / 5) ≤ 5 / 2 ^ 52 := by norm_num
  have k6 := abs_nonneg (sin (π * U))
  have k7 : (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 56 : ℝ) * (8 / 5 * |sin (π * U)|) ≤
      5 / 2 ^ 52 * |sin (π * U)| := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right k5 k6
  linarith only [k, k2, k3, k4, k7]

/-- **The total error**: the reduction (`r`), the polynomial (`d`, relative to its value `Y`) and
the kernel's rounding (`k`, relative to `Y`, and `t`). -/
theorem scp_total {S s Y q r d k t : ℝ} (hd : d < 1) (hd0 : 0 ≤ d) (hk0 : 0 ≤ k)
    (hs : |s - S| ≤ r * |S|) (hY : |Y - s| ≤ d * |Y|) (hq : |q - Y| ≤ k * |Y| + t) :
    |q - S| ≤ (r + (d + k) * (1 + r) / (1 - d)) * |S| + t := by
  have hY' : |Y| ≤ (1 + r) / (1 - d) * |S| := by
    have a1 : |Y| ≤ |s| + d * |Y| := by
      have := abs_sub_abs_le_abs_sub Y s; linarith only [hY, this]
    have a2 : |s| ≤ (1 + r) * |S| := by
      have := abs_sub_abs_le_abs_sub s S; linarith only [hs, this]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hd])]
    nlinarith
  have e : |q - S| ≤ |q - Y| + |Y - s| + |s - S| := by
    have := abs_add_three (q - Y) (Y - s) (s - S)
    rwa [show q - Y + (Y - s) + (s - S) = q - S by ring] at this
  have h3 : (d + k) * |Y| ≤ (d + k) * ((1 + r) / (1 - d) * |S|) :=
    mul_le_mul_of_nonneg_left hY' (by linarith only [hd0, hk0])
  have e2 : (r + (d + k) * (1 + r) / (1 - d)) * |S| =
      r * |S| + (d + k) * ((1 + r) / (1 - d) * |S|) := by ring
  rw [e2]
  nlinarith

end Mathri.Sin
