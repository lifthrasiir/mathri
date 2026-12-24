/-
The checks of the cells of `mathri_erfcf_cr` (`Mathri.Erfc.F32.CR.Estrin.Spec`), decided one by one in
`Mathri.Erfc.F32.CR.Estrin.Cert`.
-/
module

public import Mathri.Erf.F32.CellEst
public import Mathri.Erf.F32.CR.Estrin.Fn

@[expose] public section

namespace Mathri.Erfc

open FloatLib.Numerics Mathri.Erf

/-- The center of the cell `i`. -/
def estC (i : ℕ) : ℚ := ((i : ℤ) - 125 : ℤ) / 32

/-- A lower bound of `erfc` on `[c + a, c + b]`. -/
def erfcLow (c : ℚ) (_ b : ℚ) : ℚ := 1 - (Enclosure.erf (c + b) 90).hi

/-- The bound of the axiom `Mathri.TMD.erfcf_cell`. -/
def erfcB : ℚ := 1 / 2 ^ 49

/-- The check of the cell `i`: `erf` around its center, and the error of `erfc = 1 - erf` on the
pieces. -/
def estCellOK (T : List (BitVec 64)) (i : ℕ) (C : CellC) : Bool :=
  tayOK (estC i) (1 / 64) 13 90 C.S (1 / 2 ^ 74) &&
    cellOK 1 (-1) erfcB (erfcLow (estC i)) (rowOf T (BitVec.ofNat 32 i)) C (1 / 2 ^ 74) (1 / 64)

end Mathri.Erfc
