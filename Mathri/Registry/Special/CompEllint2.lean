/-
`comp_ellint_2f` and `comp_ellint_2`: one program each, without FMA; the binary64 one is proved within
`2^16` ulp only, so its names start at `mathri_comp_ellint_2_p16`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.CompEllint2.Promise
public import Mathri.Special.CompEllint2.F32.P0.Gen
public import Mathri.Special.CompEllint2.F64.P16.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `comp_ellint_2f` and `comp_ellint_2`: without FMA. -/
def compEllint2Entries : Entries where
  fams := [
    { F := CompEllint2.ef
      ladder := [prog CompEllint2.ofEf CompEllint2.F32.P0.Gen.certified]
      ladderNoFma := [prog CompEllint2.ofEf CompEllint2.F32.P0.Gen.certified] },
    { F := CompEllint2.e
      ladder := [prog CompEllint2.ofE CompEllint2.F64.P16.Gen.certified]
      ladderNoFma := [prog CompEllint2.ofE CompEllint2.F64.P16.Gen.certified]
      minP := 16 }]

end Mathri.Registry
