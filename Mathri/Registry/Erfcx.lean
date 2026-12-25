/-
The registration of `erfcxf` (docs/erfcxf.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Erfcx.F32.CR.Gen
public import Mathri.Erfcx.F32.IN.Gen

@[expose] public section

namespace Mathri.Registry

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
    "Mathri.Erfcx.F32.CR.Gen.spec"⟩

/-- What this module registers. -/
def erfcxEntries : Entries where
  fams := [erfcxfFam]
  inFams := [⟨Erfcx.erfcxfIn, Erfcx.ofErfcxfIn Erfcx.F32.IN.Gen.certified⟩]
  crModes32 := [erfcxfCRMode]
  anyModesIn := [Erfcx.F32.IN.Gen.any]

end Mathri.Registry
