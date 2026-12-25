/-
The registration of `gdf` (docs/gd.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Gd.Promise
public import Mathri.Special.Gd.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_gdf_p0`, without FMA, serves both ladders. -/
def gdf : Fam where
  F := Gd.gdf
  ladder := [prog Gd.of32 Gd.F32.P0.Gen.certified]
  ladderNoFma := [prog Gd.of32 Gd.F32.P0.Gen.certified]

/-- What the family registers. -/
def gdEntries : Entries where
  fams := [gdf]

end Mathri.Registry
