/-
The rows 0 to 27 of `arctan` (`Mathri.Atan.F32.CR.Row.Data`), checked by the kernel: within
`2^-50` relatively.
-/
module

public import Mathri.Atan.F32.CR.Row.Data
public import Mathri.Atan.F32.CR.Row.Check

@[expose] public section

namespace Mathri.Atan.F32.CR.Row

open Mathri.Atan.Row Data

set_option maxRecDepth 100000 in
theorem rows0a : ∀ i < 14, rowOK 50 (2 ^ 256) 0 T (0 + i) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows0b : ∀ i < 14, rowOK 50 (2 ^ 256) 0 T (14 + i) = true := by decide +kernel

end Mathri.Atan.F32.CR.Row
