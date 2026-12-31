/-
The registration of `ndtri` and `ndtrif` (docs/ndtri.md), each with FMA and without. Outside round-to-nearest the binary64
program runs one without FMA, in the caller's mode, and `ndtrif_cr` takes the directed modes from the interval version,
without FMA too; `ndtrif_p0`, without an axiom, is a work version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ndtri.F32.CR.Gen
public import Mathri.Special.Ndtri.F64.P3.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def ndtriEntries : Entries where
  -- what `mathri_ndtri_p3` runs outside round-to-nearest
  altModes64 := [Ndtri.F64.P3.Inst.alt false]
  altModes64NoFma := [Ndtri.F64.P3.Inst.alt true]
  fams := [
    { F := Ndtri.ndtrif
      ladder := [prog Ndtri.ofNdtrifCR (Ndtri.F32.CR.Gen.cr false)]
      ladderNoFma := [prog Ndtri.ofNdtrifCR (Ndtri.F32.CR.Gen.cr true)]
      work := [prog Ndtri.ofNdtrif Ndtri.F32.P0.Gen.p0]
      workNoFma := [prog Ndtri.ofNdtrif Ndtri.F32.P0.Gen.p0] },
    { F := Ndtri.ndtri64
      ladder := [prog Ndtri.ofNdtri (Ndtri.F64.P3.Inst.p3 false)]
      ladderNoFma := [prog Ndtri.ofNdtri (Ndtri.F64.P3.Inst.p3 true)]
      minP := 3 }]
  inFams := [⟨Ndtri.ndtrifIn, Ndtri.ofNdtrifIn Ndtri.F32.CR.Gen.certifiedIn⟩]
  dirs32 := [⟨"ndtrif", .mk FloatLib.Numerics.ndtri, fun v => 0 < v ∧ v < 1, Ndtri.ndtrifIn,
    Ndtri.ofNdtrifIn Ndtri.F32.CR.Gen.certifiedIn,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd.1 hd.2⟩]

end Mathri.Registry
