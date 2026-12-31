/-
The registration of `erfinv` and `erfinvf` (docs/erfinv.md): programs without FMA, for both kinds of
targets. `erfinvf_cr` takes the directed modes from the interval version; `erfinvf_p0`, without an
axiom, is a work version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Erfinv.F32.CR.Gen
public import Mathri.Special.Erfinv.F64.P2.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def erfinvEntries : Entries where
  fams := [
    { F := Erfinv.erfinvf
      ladder := [prog Erfinv.ofErfinvfCR Erfinv.F32.CR.Gen.cr]
      ladderNoFma := [prog Erfinv.ofErfinvfCR Erfinv.F32.CR.Gen.cr]
      work := [prog Erfinv.ofErfinvf Erfinv.F32.P0.Gen.p0]
      workNoFma := [prog Erfinv.ofErfinvf Erfinv.F32.P0.Gen.p0] },
    { F := Erfinv.erfinv64
      ladder := [prog Erfinv.ofErfinv Erfinv.F64.P2.Inst.erfinv]
      ladderNoFma := [prog Erfinv.ofErfinv Erfinv.F64.P2.Inst.erfinv]
      minP := 2 }]
  inFams := [⟨Erfinv.erfinvfIn, Erfinv.ofErfinvfIn Erfinv.F32.CR.Gen.certifiedIn⟩]
  dirs32 := [⟨"erfinvf", .mk FloatLib.Numerics.erfInv, fun v => |v| < 1, Erfinv.erfinvfIn,
    Erfinv.ofErfinvfIn Erfinv.F32.CR.Gen.certifiedIn,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]
  -- `mathri_erfinv_p2` uses one program, proved in every rounding mode.
  anyModes64 := [Erfinv.F64.P2.Inst.erfinvAny]

end Mathri.Registry
