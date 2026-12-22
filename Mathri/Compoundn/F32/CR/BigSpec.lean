/-
`compoundnf` for `x ≥ 2^53` (`Mathri.Compoundn.cmBig`), every `n` that does not saturate:
`(1 + x)^n` and `cmBig n x` lie strictly inside one cell of the 25-bit grid, which decides every
rounding of `(1 + x)^n` and its enclosure (`Mathri.Cbrt.F32.CellOf`). No axiom.
-/
module

public import Mathri.Compoundn.F32.CR.Big
import Mathri.Compoundn.F32.CR.BigTwo
import Mathri.Compoundn.F32.CR.BigInv
import Mathri.Compoundn.F32.CR.BigInv2

@[expose] public section

namespace Mathri.Compoundn

open FloatLib.Floats

/-- **`x ≥ 2^53`**: `n = -1`, `n = -2`, or `n = 2` below the overflow (`x < 2^64`). -/
theorem cmBig_cell {x : Binary32} (hx : F32.Fin32 x) (h53 : (2 : ℝ) ^ 53 ≤ F32.val x) {n : ℤ}
    (hn : n = -1 ∨ n = -2 ∨ (n = 2 ∧ F32.val x < 2 ^ 64)) :
    Mathri.Cbrt.F32.CellOf ((1 + F32.val x) ^ n) (cmBig n x) := by
  rcases hn with rfl | rfl | ⟨rfl, h64⟩
  · exact cmBig_m1 hx h53
  · exact cmBig_m2 hx h53
  · exact cmBig_two hx h53 h64

end Mathri.Compoundn
