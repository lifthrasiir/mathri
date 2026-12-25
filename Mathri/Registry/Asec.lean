/-
`asecf` and `asec`. The binary64 programs are work versions: no program keeps the promise of
`mathri_asec_p0`, which a family with public names must have.
-/
module

public import Mathri.Registry.Base
public import Mathri.Asec.Promise
public import Mathri.Asec.F32.P0.Gen
public import Mathri.Asec.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

/-- The registrations of `asecf` and `asec`: one program each, without FMA. -/
def asecEntries : Entries where
  fams := [
    { F := Asec.asecf
      ladder := [prog Asec.ofAsecf Asec.F32.P0.Gen.certified]
      ladderNoFma := [prog Asec.ofAsecf Asec.F32.P0.Gen.certified] },
    { F := Asec.asec
      ladder := []
      ladderNoFma := []
      work := [prog Asec.ofAsec Asec.F64.P3.Gen.certified]
      workNoFma := [prog Asec.ofAsec Asec.F64.P3.Gen.certified] }]

end Mathri.Registry
