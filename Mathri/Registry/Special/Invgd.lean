/-
The registration of `invgdf` (docs/invgd.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Invgd.Promise
public import Mathri.Special.Invgd.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_invgdf_p0`, without FMA, serves both ladders. -/
def invgdf : Fam where
  F := Invgd.invgdf
  ladder := [prog Invgd.of32 Invgd.F32.P0.Gen.certified]
  ladderNoFma := [prog Invgd.of32 Invgd.F32.P0.Gen.certified]

/-- What the family registers. -/
def invgdEntries : Entries where
  fams := [invgdf]

end Mathri.Registry
