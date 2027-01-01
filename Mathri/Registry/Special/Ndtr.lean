/-
The registration of `ndtrf` and `ndtr` (docs/ndtr.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Ndtr.F32.IN.Gen
public import Mathri.Special.Ndtr.F64.P5.Gen
public import Mathri.Special.Ndtr.F64.P5.Fma.Gen
public import Mathri.Special.Ndtr.F64.AnyMode.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_ndtrf_cr` rounds correctly in every mode without FMA: it serves both ladders and every
accuracy. -/
def ndtrf : Fam where
  F := Ndtr.ndtrf
  ladder := [prog Ndtr.of32CR Ndtr.F32.CR.Gen.cr]
  ladderNoFma := [prog Ndtr.of32CR Ndtr.F32.CR.Gen.cr]

/-- `mathri_ndtr_p5`, with FMA and without. -/
def ndtr : Fam where
  F := Ndtr.ndtr64
  minP := 5
  ladder := [prog Ndtr.of64 Ndtr.F64.P5.Fma.Gen.p5]
  ladderNoFma := [prog Ndtr.of64 Ndtr.F64.P5.Gen.p5]

/-- `mathri_ndtrf_cr` in the directed modes. -/
def ndtrfModes : CRMode32 :=
  ⟨Ndtr.ndtrf, .mk Ndtr.ndtr, fun _ => True, Ndtr.of32CR Ndtr.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Ndtr.F32.CR.Gen.spec m).1 x hx,
    "Mathri.Special.Ndtr.F32.CR.Gen.spec"⟩

/-- What the family registers. -/
def ndtrEntries : Entries where
  fams := [ndtrf, ndtr]
  inFams := [⟨Ndtr.ndtrfIn, Ndtr.of32In Ndtr.F32.IN.Gen.certified⟩]
  crModes32 := [ndtrfModes]
  anyModesIn := [Ndtr.F32.IN.Gen.any]
  -- what `mathri_ndtr_p5` runs outside round-to-nearest
  altModes64 := [Ndtr.F64.P5.Fma.Gen.alt]
  altModes64NoFma := [Ndtr.F64.AnyMode.p5]

end Mathri.Registry
