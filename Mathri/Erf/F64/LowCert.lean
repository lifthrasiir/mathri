/-
The low parts of erf's binary64 kernel are small: below `2^-11` on every cell (`ECell64.L`) and
below `2^-9·|x|` on the small path. `Mathri.Erf.e64Ker_specL` uses them, for `erfc`'s `1 - erf x`.
-/
module

public import Mathri.Erf.F64.Data
public import Mathri.Erf.F64.Poly

@[expose] public section

namespace Mathri.Erf.F64.LowCert

open Mathri.Erf Mathri.Erf.F64.Data

/-- The low parts of the cells are below `2^-11`. -/
theorem cells_L : ((List.range 94).all fun i =>
    decide ((cells.getD i ⟨0, [], 0, 0, 0⟩).L ≤ 1 / 2 ^ 11)) = true := by
  decide +kernel

/-- The low part of the small path is below `2^-9·|x|`. -/
theorem small_L : 0 ≤ smBr smallS ∧ smBr smallS + |dq (smallS.getD 0 0)| / 2 ^ 26 ≤ 1 / 2 ^ 9 := by
  decide +kernel

end Mathri.Erf.F64.LowCert
