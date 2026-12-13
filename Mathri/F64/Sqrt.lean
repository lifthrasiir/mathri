/-
The rounding error of the binary64 square root (`sqrt64`): within `u·√a + η` of `√a`, from its
value `Mathri.F64.sqrt_val`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {a : Binary64}

/-- The rounding error of `sqrt64`: within `u·√a + η` of `√a`. -/
theorem sqrt_err (ha : Fin64 a) (h0 : 0 ≤ val a) :
    |val (ExecFloat.Binary.sqrt a) - Real.sqrt (val a)| ≤ u * Real.sqrt (val a) + η := by
  rw [sqrt_val ha h0]
  have h := roundAt_err (Real.sqrt (val a))
  rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h

end Mathri.F64
