/-
The registration of `lambertwm1f` (docs/lambertwm1f.md): one program, without FMA, for both kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Lambertwm1.Promise
public import Mathri.Special.Lambertwm1.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def lambertwm1Entries : Entries where
  fams := [
    { F := Lambertwm1.lambertwm1f
      ladder := [prog Lambertwm1.ofLambertwm1f Lambertwm1.F32.P0.Gen.p0]
      ladderNoFma := [prog Lambertwm1.ofLambertwm1f Lambertwm1.F32.P0.Gen.p0] }]

end Mathri.Registry
