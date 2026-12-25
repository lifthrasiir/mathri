/-
`agmf` and `agm`: one program each, without FMA; `agm` is proved within `2^6` ulp only, so its names start
at `mathri_agm_p6`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Agm.Promise
public import Mathri.Special.Agm.F32.P0.Gen
public import Mathri.Special.Agm.F64.P6.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `agmf` and `agm`: without FMA. -/
def agmEntries : Entries where
  fams := [
    { F := Agm.agmf
      ladder := [prog Agm.ofAgmf Agm.F32.P0.Gen.certified]
      ladderNoFma := [prog Agm.ofAgmf Agm.F32.P0.Gen.certified] },
    { F := Agm.agm
      ladder := [prog Agm.ofAgm Agm.F64.P6.Gen.certified]
      ladderNoFma := [prog Agm.ofAgm Agm.F64.P6.Gen.certified]
      minP := 6 }]

end Mathri.Registry
