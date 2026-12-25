/-
`acscf` and `acsc`: one program each, without FMA, and the work version `acsc_p3`, on whose body
`acscf_p0` runs.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Acsc.Promise
public import Mathri.Special.Acsc.F32.P0.Gen
public import Mathri.Special.Acsc.F64.P0.Gen
public import Mathri.Special.Acsc.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `acscf` and `acsc`: without FMA. -/
def acscEntries : Entries where
  fams := [
    { F := Acsc.acscf
      ladder := [prog Acsc.ofAcscf Acsc.F32.P0.Gen.certified]
      ladderNoFma := [prog Acsc.ofAcscf Acsc.F32.P0.Gen.certified] },
    { F := Acsc.acsc
      ladder := [prog Acsc.ofAcsc Acsc.F64.P0.Gen.certified]
      ladderNoFma := [prog Acsc.ofAcsc Acsc.F64.P0.Gen.certified]
      work := [prog Acsc.ofAcsc Acsc.F64.P3.Gen.certified]
      workNoFma := [prog Acsc.ofAcsc Acsc.F64.P3.Gen.certified] }]

end Mathri.Registry
