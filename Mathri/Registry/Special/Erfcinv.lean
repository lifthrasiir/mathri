/-
The registration of `erfcinv` and `erfcinvf` (docs/erfcinv.md): programs without FMA, for both kinds of
targets. `erfcinvf_cr` takes the directed modes from the interval version; `erfcinvf_p0`, without an
axiom, is a work version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Erfcinv.F32.CR.Gen
public import Mathri.Special.Erfinv.F64.P2.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def erfcinvEntries : Entries where
  fams := [
    { F := Erfcinv.erfcinvf
      ladder := [prog Erfcinv.ofErfcinvfCR Erfcinv.F32.CR.Gen.cr]
      ladderNoFma := [prog Erfcinv.ofErfcinvfCR Erfcinv.F32.CR.Gen.cr]
      work := [prog Erfcinv.ofErfcinvf Erfcinv.F32.P0.Gen.p0]
      workNoFma := [prog Erfcinv.ofErfcinvf Erfcinv.F32.P0.Gen.p0] },
    { F := Erfcinv.erfcinv64
      ladder := [prog Erfcinv.ofErfcinv Erfinv.F64.P2.Inst.erfcinv]
      ladderNoFma := [prog Erfcinv.ofErfcinv Erfinv.F64.P2.Inst.erfcinv]
      minP := 2 }]
  inFams := [⟨Erfcinv.erfcinvfIn, Erfcinv.ofErfcinvfIn Erfcinv.F32.CR.Gen.certifiedIn⟩]
  dirs32 := [⟨"erfcinvf", .mk Erfinv.erfcInv, fun v => 0 < v ∧ v < 2, Erfcinv.erfcinvfIn,
    Erfcinv.ofErfcinvfIn Erfcinv.F32.CR.Gen.certifiedIn,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd.1 hd.2⟩]
  -- `mathri_erfcinv_p2` uses one program, proved in every rounding mode.
  anyModes64 := [Erfinv.F64.P2.Inst.erfcinvAny]

end Mathri.Registry
