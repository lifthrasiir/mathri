/-
The checks of the cells of `mathri_erff_cr` outside round-to-nearest (`Mathri.Erf.dirFn`), on the rows of
`Mathri.Erf.F32.CR.Estrin.DirData`, decided one by one in `Mathri.Erf.F32.CR.Estrin.DirCert` (the row at zero
is in `Mathri.Erf.F32.CR.Estrin.DirRow0`).
-/
module

public import Mathri.Erf.F32.CellEstM
public import Mathri.Erf.F32.CR.Estrin.Check

@[expose] public section

namespace Mathri.Erf

open FloatLib.Numerics

/-- The center of the cell `i`. -/
def dirC (i : ℕ) : ℚ := ((i : ℤ) - 124 : ℤ) / 32

/-- The check of the cell `i`: `erf` around its center, and the error on the pieces. -/
def dirCellOK (T : List (BitVec 64)) (i : ℕ) (C : CellC) : Bool :=
  tayOK (dirC i) (17 / 1024) 13 80 C.S (1 / 2 ^ 66) &&
    cellOKM .est8 (if i = 123 ∨ i = 125 then 15 / 16 else 13 / 16) 0 1 erfB (erfLow (dirC i)) (rowOf T (BitVec.ofNat 32 i)) C (1 / 2 ^ 66) (17 / 1024)

end Mathri.Erf
