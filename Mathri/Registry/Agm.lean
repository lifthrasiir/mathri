/-
`agmf`: one program, without FMA.
-/
module

public import Mathri.Registry.Base
public import Mathri.Agm.Promise
public import Mathri.Agm.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

/-- The registration of `agmf`: without FMA. -/
def agmEntries : Entries where
  fams := [
    { F := Agm.agmf
      ladder := [prog Agm.ofAgmf Agm.F32.P0.Gen.certified]
      ladderNoFma := [prog Agm.ofAgmf Agm.F32.P0.Gen.certified] }]

end Mathri.Registry
