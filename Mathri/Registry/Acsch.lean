/-
`acschf` and `acsch`. The binary64 programs are work versions: no program keeps the promise of
`mathri_acsch_p0`, which a family with public names must have.
-/
module

public import Mathri.Registry.Base
public import Mathri.Acsch.Promise
public import Mathri.Acsch.F32.P0.Gen
public import Mathri.Acsch.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

/-- The registrations of `acschf` and `acsch`: one program each, without FMA. -/
def acschEntries : Entries where
  fams := [
    { F := Acsch.acschf
      ladder := [prog Acsch.ofAcschf Acsch.F32.P0.Gen.certified]
      ladderNoFma := [prog Acsch.ofAcschf Acsch.F32.P0.Gen.certified] },
    { F := Acsch.acsch
      ladder := []
      ladderNoFma := []
      work := [prog Acsch.ofAcsch Acsch.F64.P2.Gen.certified]
      workNoFma := [prog Acsch.ofAcsch Acsch.F64.P2.Gen.certified] }]

end Mathri.Registry
