/-
Facts about `log(1 + x)` for the `log1p` family: its series to `x³` (`log1p_ser`) and `x⁴` (`log1p_ser4`) and to `x`
(`log1p_lin`), and a lower bound away from `0` (`log1p_abs_ge`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Mathri.Log1p

/-- The series of `log(1 + x)` to `x³`, within `2·x⁴` for `|x| ≤ 1/2`. -/
theorem log1p_ser {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * |x| ^ 4 := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith only [hx]
  have h := Real.abs_log_sub_add_sum_range_le hx1 3
  have e : Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      (∑ i ∈ Finset.range 3, (-x) ^ (i + 1) / (i + 1)) + Real.log (1 - -x) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add]; push_cast; ring
  rw [e]
  refine h.trans ?_
  rw [abs_neg]
  have h4 : 0 ≤ |x| ^ 4 := by positivity
  rw [div_le_iff₀ (by linarith only [hx]), show (3 : ℕ) + 1 = 4 from rfl]
  nlinarith only [mul_nonneg h4 (show (0 : ℝ) ≤ 1 - 2 * |x| by linarith only [hx])]

/-- The series of `log(1 + x)` to `x⁴`, within `2·|x|⁵` for `|x| ≤ 1/2`. -/
theorem log1p_ser4 {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)| ≤ 2 * |x| ^ 5 := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith only [hx]
  have h := Real.abs_log_sub_add_sum_range_le hx1 4
  have e : Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) =
      (∑ i ∈ Finset.range 4, (-x) ^ (i + 1) / (i + 1)) + Real.log (1 - -x) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add]; push_cast; ring
  rw [e]
  refine h.trans ?_
  rw [abs_neg]
  have h5 : 0 ≤ |x| ^ 5 := by positivity
  rw [div_le_iff₀ (by linarith only [hx]), show (4 : ℕ) + 1 = 5 from rfl]
  nlinarith only [mul_nonneg h5 (show (0 : ℝ) ≤ 1 - 2 * |x| by linarith only [hx])]

/-- `log(1 + x)` to `x`, within `2·x²` for `|x| ≤ 1/2`. -/
theorem log1p_lin {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith only [hx]
  have h := Real.abs_log_sub_add_sum_range_le hx1 1
  have e : Real.log (1 + x) - x =
      (∑ i ∈ Finset.range 1, (-x) ^ (i + 1) / (i + 1)) + Real.log (1 - -x) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add]; push_cast; ring
  rw [e]
  refine h.trans ?_
  rw [abs_neg, div_le_iff₀ (by linarith only [hx]), show (1 : ℕ) + 1 = 2 from rfl, ← sq_abs x]
  nlinarith only [mul_nonneg (sq_nonneg |x|) (show (0 : ℝ) ≤ 1 - 2 * |x| by linarith only [hx])]

/-- `|log(1 + x)| ≥ a/2` for `x > -1` and `0 ≤ a ≤ min(|x|, 1)`. -/
theorem log1p_abs_ge {x : ℝ} (h1 : -1 < x) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ |x|) (ha1 : a ≤ 1) :
    a / 2 ≤ |Real.log (1 + x)| := by
  have hp : 0 < 1 + x := by linarith only [h1]
  rcases le_or_gt 0 x with h0 | h0
  · have k := Real.one_sub_inv_le_log_of_pos hp
    have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [h0])
    rw [abs_of_nonneg hl]
    rw [abs_of_nonneg h0] at ha
    have : a / 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, le_div_iff₀ hp]
      nlinarith only [ha, ha1, h0]
    linarith only [this, k]
  · have k := Real.log_le_sub_one_of_pos hp
    rw [abs_of_neg h0] at ha
    have hl : Real.log (1 + x) < 0 := by linarith only [k, h0]
    rw [abs_of_neg hl]
    linarith only [k, ha, ha0]

end Mathri.Log1p
