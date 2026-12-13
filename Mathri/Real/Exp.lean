/-
Facts about the exponential used by `exp`: `e^x = 2^(x/log 2)`, so that the base-2 machinery of
`exp2` applies to `x/log 2`.
-/
module

public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Real

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `e^x = 2^(x/log 2)`. -/
theorem exp_eq_two_rpow (x : ℝ) : Real.exp x = (2 : ℝ) ^ (x / Real.log 2) := by
  rw [two_rpow_eq, div_mul_cancel₀ _ log2_pos.ne']

end Mathri.Real
