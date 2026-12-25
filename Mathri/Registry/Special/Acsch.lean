/-
`acschf` and `acsch`: one program each, without FMA, and the work version `acsch_p2`, on whose body
`acschf_p0` runs.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Acsch.Promise
public import Mathri.Special.Acsch.F32.P0.Gen
public import Mathri.Special.Acsch.F64.P0.Gen
public import Mathri.Special.Acsch.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `acschf` and `acsch`: without FMA. -/
def acschEntries : Entries where
  fams := [
    { F := Acsch.acschf
      ladder := [prog Acsch.ofAcschf Acsch.F32.P0.Gen.certified]
      ladderNoFma := [prog Acsch.ofAcschf Acsch.F32.P0.Gen.certified] },
    { F := Acsch.acsch
      ladder := [prog Acsch.ofAcsch Acsch.F64.P0.Gen.certified]
      ladderNoFma := [prog Acsch.ofAcsch Acsch.F64.P0.Gen.certified]
      work := [prog Acsch.ofAcsch Acsch.F64.P2.Gen.certified]
      workNoFma := [prog Acsch.ofAcsch Acsch.F64.P2.Gen.certified] }]

end Mathri.Registry
