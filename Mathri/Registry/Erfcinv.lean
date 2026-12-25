/-
The registration of `erfcinv` and `erfcinvf` (docs/erfcinv.md): one program each, without FMA, for both
kinds of targets.
-/
module

public import Mathri.Registry.Base
public import Mathri.Erfcinv.F32.P0.Gen
public import Mathri.Erfcinv.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

def erfcinvEntries : Entries where
  fams := [
    { F := Erfcinv.erfcinvf
      ladder := [prog Erfcinv.ofErfcinvf Erfcinv.F32.P0.Gen.p0]
      ladderNoFma := [prog Erfcinv.ofErfcinvf Erfcinv.F32.P0.Gen.p0] },
    { F := Erfcinv.erfcinv64
      ladder := [prog Erfcinv.ofErfcinv Erfcinv.F64.P2.Gen.p2]
      ladderNoFma := [prog Erfcinv.ofErfcinv Erfcinv.F64.P2.Gen.p2]
      minP := 2 }]

end Mathri.Registry
