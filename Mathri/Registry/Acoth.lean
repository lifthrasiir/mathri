/-
`acothf` and `acoth`. The binary64 programs are work versions: no program keeps the promise of
`mathri_acoth_p0`, which a family with public names must have.
-/
module

public import Mathri.Registry.Base
public import Mathri.Acoth.Promise
public import Mathri.Acoth.F32.P0.Gen
public import Mathri.Acoth.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

/-- The registrations of `acothf` and `acoth`: one program each, without FMA. -/
def acothEntries : Entries where
  fams := [
    { F := Acoth.acothf
      ladder := [prog Acoth.ofAcothf Acoth.F32.P0.Gen.certified]
      ladderNoFma := [prog Acoth.ofAcothf Acoth.F32.P0.Gen.certified] },
    { F := Acoth.acoth
      ladder := []
      ladderNoFma := []
      work := [prog Acoth.ofAcoth Acoth.F64.P2.Gen.certified]
      workNoFma := [prog Acoth.ofAcoth Acoth.F64.P2.Gen.certified] }]

end Mathri.Registry
