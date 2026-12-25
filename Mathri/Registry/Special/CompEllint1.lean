/-
`comp_ellint_1f` and `comp_ellint_1`: one program each, without FMA; the binary64 one is proved within
`2^5` ulp only, so its names start at `mathri_comp_ellint_1_p5`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.CompEllint1.Promise
public import Mathri.Special.CompEllint1.F32.P0.Gen
public import Mathri.Special.CompEllint1.F64.P5.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `comp_ellint_1f` and `comp_ellint_1`: without FMA. -/
def compEllint1Entries : Entries where
  fams := [
    { F := CompEllint1.kf
      ladder := [prog CompEllint1.ofKf CompEllint1.F32.P0.Gen.certified]
      ladderNoFma := [prog CompEllint1.ofKf CompEllint1.F32.P0.Gen.certified] },
    { F := CompEllint1.k
      ladder := [prog CompEllint1.ofK CompEllint1.F64.P5.Gen.certified]
      ladderNoFma := [prog CompEllint1.ofK CompEllint1.F64.P5.Gen.certified]
      minP := 5 }]

end Mathri.Registry
