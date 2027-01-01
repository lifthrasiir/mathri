/-
The registration of `dawsonf` (docs/dawsonf.md) and `dawson` (docs/dawson.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Dawson.F32.P0.Gen
public import Mathri.Special.Dawson.F32.CR.Gen
public import Mathri.Special.Dawson.F32.IN.Gen
public import Mathri.Special.Dawson.F64.P4.Gen
public import Mathri.Special.Dawson.F64.P4.Fma.Gen
public import Mathri.Special.Dawson.F64.AnyMode.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `dawsonf`: one program, correctly rounded in every rounding mode, with no FMA, for every accuracy
on every target. `p0` is the same kernel without the exceptions of `cr`, and rests on no axiom: a
work version. -/
def dawsonfFam : Fam where
  F := Dawson.dawsonf
  ladder := [prog Dawson.ofDawsonfCR Dawson.F32.CR.Gen.cr]
  ladderNoFma := [prog Dawson.ofDawsonfCR Dawson.F32.CR.Gen.cr]
  work := [prog Dawson.ofDawsonf Dawson.F32.P0.Gen.p0]
  workNoFma := [prog Dawson.ofDawsonf Dawson.F32.P0.Gen.p0]

/-- `dawson`: within 16 ulp in every rounding mode, a program with FMA and one without. -/
def dawsonFam : Fam where
  F := Dawson.dawson64
  ladder := [prog Dawson.ofDawson Dawson.F64.P4.Fma.Gen.p4]
  ladderNoFma := [prog Dawson.ofDawson Dawson.F64.P4.Gen.p4]
  minP := 4

/-- What this module registers. -/
def dawsonEntries : Entries where
  fams := [dawsonfFam, dawsonFam]
  inFams := [⟨Dawson.dawsonfIn, Dawson.ofDawsonfIn Dawson.F32.IN.Gen.certified⟩]
  crModes32 := [⟨Dawson.dawsonf, .mk Dawson.dawsonR, fun _ => True,
    Dawson.ofDawsonfCR Dawson.F32.CR.Gen.cr, rfl, fun {m} _ x hx _ h0 => by
      rw [Erased.out_mk] at h0 ⊢
      exact (Dawson.F32.CR.Gen.spec m).1 x hx fun e => h0 (by rw [e, Dawson.dawsonR_zero]),
    "Mathri.Special.Dawson.F32.CR.Gen.spec"⟩]
  anyModesIn := [Dawson.F32.IN.Gen.any]
  -- what `mathri_dawson_p4` runs outside round-to-nearest
  altModes64 := [Dawson.F64.P4.Fma.Gen.alt]
  altModes64NoFma := [Dawson.F64.AnyMode.p4]

end Mathri.Registry
