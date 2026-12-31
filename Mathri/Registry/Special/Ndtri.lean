/-
The registration of `ndtri` and `ndtrif` (docs/ndtri.md): the binary64 program has no FMA, for
both kinds of targets, `ndtrif_cr` a version with it. `ndtrif_cr` takes the directed modes from the interval
version, without FMA too; `ndtrif_p0`, without an axiom, is a work version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ndtri.F32.CR.Gen
public import Mathri.Special.Ndtri.F64.P3.Gen
public import Mathri.Special.Ndtri.F64.AnyMode.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def ndtriEntries : Entries where
  -- what `mathri_ndtri_p3` runs outside round-to-nearest
  altModes64 := [Ndtri.F64.AnyMode.p3]
  fams := [
    { F := Ndtri.ndtrif
      ladder := [prog Ndtri.ofNdtrifCR (Ndtri.F32.CR.Gen.cr false)]
      ladderNoFma := [prog Ndtri.ofNdtrifCR (Ndtri.F32.CR.Gen.cr true)]
      work := [prog Ndtri.ofNdtrif Ndtri.F32.P0.Gen.p0]
      workNoFma := [prog Ndtri.ofNdtrif Ndtri.F32.P0.Gen.p0] },
    { F := Ndtri.ndtri64
      ladder := [prog Ndtri.ofNdtri Ndtri.F64.P3.Gen.p3]
      ladderNoFma := [prog Ndtri.ofNdtri Ndtri.F64.P3.Gen.p3]
      minP := 3 }]
  inFams := [⟨Ndtri.ndtrifIn, Ndtri.ofNdtrifIn Ndtri.F32.CR.Gen.certifiedIn⟩]
  dirs32 := [⟨"ndtrif", .mk FloatLib.Numerics.ndtri, fun v => 0 < v ∧ v < 1, Ndtri.ndtrifIn,
    Ndtri.ofNdtrifIn Ndtri.F32.CR.Gen.certifiedIn,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd.1 hd.2⟩]

end Mathri.Registry
