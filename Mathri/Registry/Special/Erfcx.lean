/-
The registration of `erfcxf` (docs/erfcxf.md) and `erfcx` (docs/erfcx.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Erfcx.F32.CR.Gen
public import Mathri.Special.Erfcx.F32.IN.Gen
public import Mathri.Special.Erfcx.F64.P3.Gen
public import Mathri.Special.Erfcx.F64.P3.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `erfcxf`: one program, correctly rounded in every rounding mode, with no FMA, for every
accuracy on every target. -/
def erfcxfFam : Fam where
  F := Erfcx.erfcxf
  ladder := [prog Erfcx.ofErfcxfCR Erfcx.F32.CR.Gen.cr]
  ladderNoFma := [prog Erfcx.ofErfcxfCR Erfcx.F32.CR.Gen.cr]

/-- `erfcxf_cr` in the directed modes. -/
def erfcxfCRMode : CRMode32 :=
  ⟨Erfcx.erfcxf, .mk FloatLib.Numerics.erfcx, fun _ => True, Erfcx.ofErfcxfCR Erfcx.F32.CR.Gen.cr,
    rfl, fun {m} _ x hx _ _ => by
      rw [Erased.out_mk]; exact (Erfcx.F32.CR.Gen.spec m).1 x hx,
    "Mathri.Special.Erfcx.F32.CR.Gen.spec"⟩

/-- `erfcx` within 8 ulp, with FMA and without. The FMA ladder's is proved in
round-to-nearest and runs the FMA-free one in the other modes (`altModes64`); the FMA-free one is
proved in every mode. -/
def erfcxFam : Fam where
  F := Erfcx.erfcx64
  ladder := [prog Erfcx.ofErfcx Erfcx.F64.P3.Gen.p3]
  ladderNoFma := [prog Erfcx.ofErfcx Erfcx.F64.P3.NoFma.p3]
  minP := 3

/-- What this module registers. -/
def erfcxEntries : Entries where
  fams := [erfcxfFam, erfcxFam]
  inFams := [⟨Erfcx.erfcxfIn, Erfcx.ofErfcxfIn Erfcx.F32.IN.Gen.certified⟩]
  crModes32 := [erfcxfCRMode]
  anyModesIn := [Erfcx.F32.IN.Gen.any]
  -- what `mathri_erfcx_p3` runs outside round-to-nearest, with and without FMA
  altModes64 := [Erfcx.F64.P3.NoFma.altFma]
  anyModes64NoFma := [Erfcx.F64.P3.NoFma.any]

end Mathri.Registry
