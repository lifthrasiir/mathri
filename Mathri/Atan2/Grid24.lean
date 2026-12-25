/-
Rational multiples of `2^-24`, as the checks of the tables decide them: the table points of the binary64
`atan2` and `atan2pi`, whose products by the parts of a split operand are exact.
-/
module

public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan2

/-- The check of a multiple of `2^-24`. -/
def grid24 (t : ℚ) : Bool := decide (((t * 2 ^ 24).num : ℚ) = t * 2 ^ 24)

theorem grid24_spec {t : ℚ} (h : grid24 t = true) : Mathri.NoFma.IsMul (-24) (t : ℝ) := by
  refine ⟨(t * 2 ^ 24).num, ?_⟩
  have := congrArg (Rat.cast (K := ℝ)) (of_decide_eq_true h)
  push_cast at this
  rw [this, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; ring

end Mathri.Atan2
