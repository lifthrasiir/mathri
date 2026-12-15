/-
The binary32 `log2` through the direct checks of `log` (`Mathri.Log.F32.CR.cellOK_sound` with `two`):
`logb_eq`, `log2 v = log v / lam true`.
-/
module

public import Mathri.Log.F32.CR.TMDCell

@[expose] public section

namespace Mathri.Log2.F32.CR

open Mathri.F32 Mathri.Log.F32.CR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem logb_eq (v : ℝ) : Real.logb 2 v = Real.log v / lam true := by
  simp [Real.logb, lam]

end Mathri.Log2.F32.CR
