/-
The registration of `ndtri` and `ndtrif` (docs/ndtri.md), each with FMA and without. Outside round-to-nearest the binary64
program runs one without FMA, in the caller's mode, and `ndtrif_cr` and `ndtrif_in` run in every mode themselves; `ndtrif_p0`, without an axiom, is a work version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ndtri.F32.CR.Gen
public import Mathri.Special.Ndtri.F64.P3.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_ndtrif_cr` in every mode, with FMA. -/
def ndtrifModes : CRMode32 :=
  ⟨Ndtri.ndtrif, .mk FloatLib.Numerics.ndtri, fun v => 0 < v ∧ v < 1, Ndtri.ofNdtrifCR (Ndtri.F32.CR.Gen.cr false), rfl,
    fun {m} _ x hx hd hf => by
      rw [Erased.out_mk] at hf ⊢; exact Ndtri.F32.CR.Gen.isRound m false hx hd.1 hd.2 hf,
    "Mathri.Special.Ndtri.F32.CR.Gen.isRound"⟩

/-- The same without FMA. -/
def ndtrifModesNoFma : CRMode32 :=
  ⟨Ndtri.ndtrif, .mk FloatLib.Numerics.ndtri, fun v => 0 < v ∧ v < 1, Ndtri.ofNdtrifCR (Ndtri.F32.CR.Gen.cr true), rfl,
    fun {m} _ x hx hd hf => by
      rw [Erased.out_mk] at hf ⊢; exact Ndtri.F32.CR.Gen.isRound m true hx hd.1 hd.2 hf,
    "Mathri.Special.Ndtri.F32.CR.Gen.isRound"⟩

def ndtriEntries : Entries where
  -- what `mathri_ndtri_p3` runs outside round-to-nearest
  altModes64 := [Ndtri.F64.P3.Inst.altRow]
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
  -- `mathri_ndtrif_cr` and `_in` keep the caller's mode
  crModes32 := [ndtrifModes]
  crModes32NoFma := [ndtrifModesNoFma]
  anyModesIn := [Ndtri.F32.CR.Gen.any]

end Mathri.Registry
