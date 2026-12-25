/-
The registration of `ndtri` and `ndtrif` (docs/ndtri.md): one program each, without FMA, for both
kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Ndtri.F32.P0.Gen
public import Mathri.Ndtri.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

def ndtriEntries : Entries where
  fams := [
    { F := Ndtri.ndtrif
      ladder := [prog Ndtri.ofNdtrif Ndtri.F32.P0.Gen.p0]
      ladderNoFma := [prog Ndtri.ofNdtrif Ndtri.F32.P0.Gen.p0] },
    { F := Ndtri.ndtri64
      ladder := [prog Ndtri.ofNdtri Ndtri.F64.P3.Gen.p3]
      ladderNoFma := [prog Ndtri.ofNdtri Ndtri.F64.P3.Gen.p3]
      minP := 3 }]

end Mathri.Registry
