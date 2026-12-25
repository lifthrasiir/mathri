/-
The registration of `erfinv` and `erfinvf` (docs/erfinv.md): one program each, without FMA, for both
kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Erfinv.F32.P0.Gen
public import Mathri.Erfinv.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

def erfinvEntries : Entries where
  fams := [
    { F := Erfinv.erfinvf
      ladder := [prog Erfinv.ofErfinvf Erfinv.F32.P0.Gen.p0]
      ladderNoFma := [prog Erfinv.ofErfinvf Erfinv.F32.P0.Gen.p0] },
    { F := Erfinv.erfinv64
      ladder := [prog Erfinv.ofErfinv Erfinv.F64.P2.Gen.p2]
      ladderNoFma := [prog Erfinv.ofErfinv Erfinv.F64.P2.Gen.p2]
      minP := 2 }]

end Mathri.Registry
