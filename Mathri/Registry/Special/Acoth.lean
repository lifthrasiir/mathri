/-
`acothf` and `acoth`: one program each, without FMA, and the work version `acoth_p2`, on whose body
`acothf_p0` runs.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Acoth.Promise
public import Mathri.Special.Acoth.F32.P0.Gen
public import Mathri.Special.Acoth.F64.P0.Gen
public import Mathri.Special.Acoth.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `acothf` and `acoth`: without FMA. -/
def acothEntries : Entries where
  fams := [
    { F := Acoth.acothf
      ladder := [prog Acoth.ofAcothf Acoth.F32.P0.Gen.certified]
      ladderNoFma := [prog Acoth.ofAcothf Acoth.F32.P0.Gen.certified] },
    { F := Acoth.acoth
      ladder := [prog Acoth.ofAcoth Acoth.F64.P0.Gen.certified]
      ladderNoFma := [prog Acoth.ofAcoth Acoth.F64.P0.Gen.certified]
      work := [prog Acoth.ofAcoth Acoth.F64.P2.Gen.certified]
      workNoFma := [prog Acoth.ofAcoth Acoth.F64.P2.Gen.certified] }]

end Mathri.Registry
