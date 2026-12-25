/-
`asechf` and `asech`: one program each, without FMA, and the work version `asech_p3`, on whose body
`asechf_p0` runs.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Asech.Promise
public import Mathri.Special.Asech.F32.P0.Gen
public import Mathri.Special.Asech.F64.P0.Gen
public import Mathri.Special.Asech.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `asechf` and `asech`: without FMA. -/
def asechEntries : Entries where
  fams := [
    { F := Asech.asechf
      ladder := [prog Asech.ofAsechf Asech.F32.P0.Gen.certified]
      ladderNoFma := [prog Asech.ofAsechf Asech.F32.P0.Gen.certified] },
    { F := Asech.asech
      ladder := [prog Asech.ofAsech Asech.F64.P0.Gen.certified]
      ladderNoFma := [prog Asech.ofAsech Asech.F64.P0.Gen.certified]
      work := [prog Asech.ofAsech Asech.F64.P3.Gen.certified]
      workNoFma := [prog Asech.ofAsech Asech.F64.P3.Gen.certified] }]

end Mathri.Registry
