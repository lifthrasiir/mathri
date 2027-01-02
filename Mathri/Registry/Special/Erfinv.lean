/-
The registration of `erfinv` and `erfinvf` (docs/erfinv.md), each with FMA and without. Outside round-to-nearest the binary64
program runs one without FMA, in the caller's mode, and `erfinvf_cr` and `erfinvf_in` run in every mode themselves; `erfinvf_p0`, without an axiom, is a work version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Erfinv.F32.CR.Gen
public import Mathri.Special.Erfinv.F64.P2.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_erfinvf_cr` in every mode, with FMA. -/
def erfinvfModes : CRMode32 :=
  ⟨Erfinv.erfinvf, .mk FloatLib.Numerics.erfInv, fun v => |v| < 1, Erfinv.ofErfinvfCR (Erfinv.F32.CR.Gen.cr false), rfl,
    fun {m} _ x hx hd hf => by
      rw [Erased.out_mk] at hf ⊢; exact Erfinv.F32.CR.Gen.isRound m false hx hd hf,
    "Mathri.Special.Erfinv.F32.CR.Gen.isRound"⟩

/-- The same without FMA. -/
def erfinvfModesNoFma : CRMode32 :=
  ⟨Erfinv.erfinvf, .mk FloatLib.Numerics.erfInv, fun v => |v| < 1, Erfinv.ofErfinvfCR (Erfinv.F32.CR.Gen.cr true), rfl,
    fun {m} _ x hx hd hf => by
      rw [Erased.out_mk] at hf ⊢; exact Erfinv.F32.CR.Gen.isRound m true hx hd hf,
    "Mathri.Special.Erfinv.F32.CR.Gen.isRound"⟩

def erfinvEntries : Entries where
  fams := [
    { F := Erfinv.erfinvf
      ladder := [prog Erfinv.ofErfinvfCR (Erfinv.F32.CR.Gen.cr false)]
      ladderNoFma := [prog Erfinv.ofErfinvfCR (Erfinv.F32.CR.Gen.cr true)]
      work := [prog Erfinv.ofErfinvf Erfinv.F32.P0.Gen.p0]
      workNoFma := [prog Erfinv.ofErfinvf Erfinv.F32.P0.Gen.p0] },
    { F := Erfinv.erfinv64
      ladder := [prog Erfinv.ofErfinv (Erfinv.F64.P2.Inst.erfinv false)]
      ladderNoFma := [prog Erfinv.ofErfinv (Erfinv.F64.P2.Inst.erfinv true)]
      minP := 2 }]
  inFams := [⟨Erfinv.erfinvfIn, Erfinv.ofErfinvfIn Erfinv.F32.CR.Gen.certifiedIn⟩]
  -- `mathri_erfinvf_cr` and `_in` keep the caller's mode
  crModes32 := [erfinvfModes]
  crModes32NoFma := [erfinvfModesNoFma]
  anyModesIn := [Erfinv.F32.CR.Gen.any]
  -- what `mathri_erfinv_p2` runs outside round-to-nearest
  altModes64 := [Erfinv.F64.P2.Inst.erfinvAlt false]
  altModes64NoFma := [Erfinv.F64.P2.Inst.erfinvAlt true]

end Mathri.Registry
