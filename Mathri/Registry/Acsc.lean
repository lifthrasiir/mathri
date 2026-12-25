/-
`acscf` and `acsc`. The binary64 programs are work versions: no program keeps the promise of
`mathri_acsc_p0`, which a family with public names must have.
-/
module

public import Mathri.Registry.Base
public import Mathri.Acsc.Promise
public import Mathri.Acsc.F32.P0.Gen
public import Mathri.Acsc.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

/-- The registrations of `acscf` and `acsc`: one program each, without FMA. -/
def acscEntries : Entries where
  fams := [
    { F := Acsc.acscf
      ladder := [prog Acsc.ofAcscf Acsc.F32.P0.Gen.certified]
      ladderNoFma := [prog Acsc.ofAcscf Acsc.F32.P0.Gen.certified] },
    { F := Acsc.acsc
      ladder := []
      ladderNoFma := []
      work := [prog Acsc.ofAcsc Acsc.F64.P3.Gen.certified]
      workNoFma := [prog Acsc.ofAcsc Acsc.F64.P3.Gen.certified] }]

end Mathri.Registry
