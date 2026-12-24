/-
The checks of the cells of `mathri_erff_cr` (`Mathri.Erf.F32.CR.Estrin.Spec`), decided one by one in
`Mathri.Erf.F32.CR.Estrin.Cert`.
-/
module

public import Mathri.Erf.F32.CellEst
public import Mathri.Erf.F32.CR.Estrin.Fn

@[expose] public section

namespace Mathri.Erf

open FloatLib.Numerics

/-- The center of the cell `i`. -/
def estC (i : ℕ) : ℚ := ((i : ℤ) - 62 : ℤ) / 16

/-- A lower bound of `|erf|` on `[c + a, c + b]`, `c ≠ 0` farther from `0` than `a` and `b`. -/
def erfLow (c : ℚ) (a b : ℚ) : ℚ :=
  if 0 < c then (Enclosure.erf (c + a) 80).lo else (Enclosure.erf (-(c + b)) 80).lo

/-- The check of the cell `i`: `erf` around its center, and the error on the pieces. -/
def estCellOK (T : List (BitVec 64)) (i : ℕ) (C : CellC) : Bool :=
  tayOK (estC i) (1 / 32) 13 80 C.S (1 / 2 ^ 66) &&
    cellOK 0 1 erfB (erfLow (estC i)) (rowOf T (BitVec.ofNat 32 i)) C (1 / 2 ^ 66) (1 / 32)

end Mathri.Erf
