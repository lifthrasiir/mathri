/-
`asechf` and `asech`. The binary64 programs are work versions: no program keeps the promise of
`mathri_asech_p0`, which a family with public names must have.
-/
module

public import Mathri.Registry.Base
public import Mathri.Asech.Promise
public import Mathri.Asech.F32.P0.Gen
public import Mathri.Asech.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

/-- The registrations of `asechf` and `asech`: one program each, without FMA. -/
def asechEntries : Entries where
  fams := [
    { F := Asech.asechf
      ladder := [prog Asech.ofAsechf Asech.F32.P0.Gen.certified]
      ladderNoFma := [prog Asech.ofAsechf Asech.F32.P0.Gen.certified] },
    { F := Asech.asech
      ladder := []
      ladderNoFma := []
      work := [prog Asech.ofAsech Asech.F64.P3.Gen.certified]
      workNoFma := [prog Asech.ofAsech Asech.F64.P3.Gen.certified] }]

end Mathri.Registry
