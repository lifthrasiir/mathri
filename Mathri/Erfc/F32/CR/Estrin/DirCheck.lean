/-
The checks of the cells of `mathri_erfcf_cr` outside round-to-nearest (`Mathri.Erf.dirFn`), on the rows of
`Mathri.Erfc.F32.CR.Estrin.DirData`, decided one by one in `Mathri.Erfc.F32.CR.Estrin.DirCert`.
-/
module

public import Mathri.Erf.F32.CellEstM
public import Mathri.Erfc.F32.CR.Estrin.Check

@[expose] public section

namespace Mathri.Erfc

open FloatLib.Numerics Mathri.Erf

/-- The center of the cell `i`. -/
def dirC (i : ℕ) : ℚ := ((i : ℤ) - 95 : ℤ) / 32

/-- The check of the cell `i`: `erf` around its center, and the error of `erfc = 1 - erf` on the
pieces. -/
def dirCellOK (T : List (BitVec 64)) (i : ℕ) (C : CellC) : Bool :=
  tayOK (dirC i) (17 / 1024) 13 90 C.S (1 / 2 ^ 80) &&
    cellOKM .est8d (9 / 16) 1 (-1) erfcB (erfcLow (dirC i)) (rowOf T (BitVec.ofNat 32 i)) C (1 / 2 ^ 80)
      (17 / 1024)

end Mathri.Erfc
