/-
The registration of `lambertw0f` (docs/lambertw0f.md): one program, without FMA, for both kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Lambertw0.Promise
public import Mathri.Special.Lambertw0.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def lambertw0Entries : Entries where
  fams := [
    { F := Lambertw0.lambertw0f
      ladder := [prog Lambertw0.ofLambertw0f Lambertw0.F32.P0.Gen.p0]
      ladderNoFma := [prog Lambertw0.ofLambertw0f Lambertw0.F32.P0.Gen.p0] }]

end Mathri.Registry
