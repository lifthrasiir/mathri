/-
`cos v - 1` as `-2·sin²(v/2)`, and near `0`.
-/
module

public import Mathri.Special.Cosm1.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.Cosm1

/-- `cos v - 1 = -2·sin(v/2)·sin(v/2)`. -/
theorem cosm1_half (v : ℝ) : cosm1R v = -2 * Real.sin (v / 2) * Real.sin (v / 2) := by
  have h := Real.cos_two_mul (v / 2)
  have h2 := Real.sin_sq_add_cos_sq (v / 2)
  rw [show 2 * (v / 2) = v by ring] at h
  unfold cosm1R
  linear_combination h + 2 * h2

/-- `|cos v - 1| ≤ v²/2`. -/
theorem cosm1_le (v : ℝ) : |cosm1R v| ≤ v ^ 2 / 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := v)
  have h2 := Real.cos_le_one v
  unfold cosm1R
  rw [abs_of_nonpos (by linarith only [h2])]
  linarith only [h1]

theorem cosm1_abs (v : ℝ) : cosm1R |v| = cosm1R v := by unfold cosm1R; rw [Real.cos_abs]

/-- `cos v - 1` is within `2^-55` relatively of `-v²/2` for `|v| < 2^-26`. -/
theorem cosm1_small {v : ℝ} (h : |v| ≤ 1 / 2 ^ 26) :
    |-(v ^ 2 / 2) - cosm1R v| ≤ 1 / 2 ^ 55 * |cosm1R v| := by
  have hb := Real.cos_bound (x := v) (h.trans (by norm_num))
  have ha := abs_nonneg v
  have e : |-(v ^ 2 / 2) - cosm1R v| = |Real.cos v - (1 - v ^ 2 / 2)| := by
    rw [abs_sub_comm]; unfold cosm1R; congr 1; ring
  have h2 : |v| ^ 2 ≤ 1 / 2 ^ 52 := by
    calc |v| ^ 2 ≤ (1 / 2 ^ 26) ^ 2 := by gcongr
      _ = 1 / 2 ^ 52 := by norm_num
  have h4 : |v| ^ 4 ≤ 1 / 2 ^ 52 * |v| ^ 2 := by
    rw [show |v| ^ 4 = |v| ^ 2 * |v| ^ 2 by ring]; gcongr
  have p2 : 0 ≤ |v| ^ 2 := by positivity
  have hl : v ^ 2 / 2 - |cosm1R v| ≤ |-(v ^ 2 / 2) - cosm1R v| := by
    have := abs_sub_abs_le_abs_sub (-(v ^ 2 / 2)) (cosm1R v)
    rwa [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ v ^ 2 / 2)] at this
  rw [e] at hl ⊢
  have q := sq_abs v
  linarith only [hb, h4, p2, hl, q]

end Mathri.Special.Cosm1
