/-
Twin regions for the cells of the 25-bit grid (`Mathri.F32.g25`): the 25-bit grid is binary32's
numbers and their midpoints, so a region is checked twice, once against the midpoints (its own
`pt = false`) and once against the numbers (`pt = true`), with the same constants and lanes. Only
the excepted lanes differ.
-/
module

public import Mathri.F32.LaneTanh

@[expose] public section

namespace Mathri.Sinh.F32.CR.CellPoly

open Mathri.LaneGeo

/-- The region `R` checked against binary32's numbers, with its own excepted lanes. -/
def twinH (R : RegionH) (exc : List (Nat × Nat)) : RegionH :=
  { R with C := { R.C with pt := true }, exc := exc }

/-- The region `R` checked against binary32's numbers, with its own excepted lanes. -/
def twinT (R : RegionT) (exc : List (Nat × Nat)) : RegionT :=
  { R with C := { R.C with pt := true }, exc := exc }

end Mathri.Sinh.F32.CR.CellPoly
