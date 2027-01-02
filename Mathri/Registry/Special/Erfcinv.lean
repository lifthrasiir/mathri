/-
The registration of `erfcinv` and `erfcinvf` (docs/erfcinv.md), each with FMA and without. Outside round-to-nearest the binary64
program runs one without FMA, in the caller's mode, and `erfcinvf_cr` and `erfcinvf_in` run in every mode themselves; `erfcinvf_p0`, without an axiom, is a work version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Erfcinv.F32.CR.Gen
public import Mathri.Special.Erfinv.F64.P2.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_erfcinvf_cr` in every mode, with FMA. -/
def erfcinvfModes : CRMode32 :=
  ⟨Erfcinv.erfcinvf, .mk Erfinv.erfcInv, fun v => 0 < v ∧ v < 2, Erfcinv.ofErfcinvfCR (Erfcinv.F32.CR.Gen.cr false), rfl,
    fun {m} _ x hx hd hf => by
      rw [Erased.out_mk] at hf ⊢; exact Erfcinv.F32.CR.Gen.isRound m false hx hd.1 hd.2 hf,
    "Mathri.Special.Erfcinv.F32.CR.Gen.isRound"⟩

/-- The same without FMA. -/
def erfcinvfModesNoFma : CRMode32 :=
  ⟨Erfcinv.erfcinvf, .mk Erfinv.erfcInv, fun v => 0 < v ∧ v < 2, Erfcinv.ofErfcinvfCR (Erfcinv.F32.CR.Gen.cr true), rfl,
    fun {m} _ x hx hd hf => by
      rw [Erased.out_mk] at hf ⊢; exact Erfcinv.F32.CR.Gen.isRound m true hx hd.1 hd.2 hf,
    "Mathri.Special.Erfcinv.F32.CR.Gen.isRound"⟩

def erfcinvEntries : Entries where
  fams := [
    { F := Erfcinv.erfcinvf
      ladder := [prog Erfcinv.ofErfcinvfCR (Erfcinv.F32.CR.Gen.cr false)]
      ladderNoFma := [prog Erfcinv.ofErfcinvfCR (Erfcinv.F32.CR.Gen.cr true)]
      work := [prog Erfcinv.ofErfcinvf Erfcinv.F32.P0.Gen.p0]
      workNoFma := [prog Erfcinv.ofErfcinvf Erfcinv.F32.P0.Gen.p0] },
    { F := Erfcinv.erfcinv64
      ladder := [prog Erfcinv.ofErfcinv (Erfinv.F64.P2.Inst.erfcinv false)]
      ladderNoFma := [prog Erfcinv.ofErfcinv (Erfinv.F64.P2.Inst.erfcinv true)]
      minP := 2 }]
  inFams := [⟨Erfcinv.erfcinvfIn, Erfcinv.ofErfcinvfIn Erfcinv.F32.CR.Gen.certifiedIn⟩]
  -- `mathri_erfcinvf_cr` and `_in` keep the caller's mode
  crModes32 := [erfcinvfModes]
  crModes32NoFma := [erfcinvfModesNoFma]
  anyModesIn := [Erfcinv.F32.CR.Gen.any]
  -- what `mathri_erfcinv_p2` runs outside round-to-nearest
  altModes64 := [Erfinv.F64.P2.Inst.erfcinvAlt false]
  altModes64NoFma := [Erfinv.F64.P2.Inst.erfcinvAlt true]

end Mathri.Registry
