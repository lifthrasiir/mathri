/-
The registration of `expx2f` and `expx2` (docs/expx2.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Expx2.F32.IN.Gen
public import Mathri.Special.Expx2.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_expx2f_cr` rounds correctly in every mode without FMA: it serves both ladders and every
accuracy. -/
def expx2f : Fam where
  F := Expx2.expx2f
  ladder := [prog Expx2.of32CR Expx2.F32.CR.Gen.cr]
  ladderNoFma := [prog Expx2.of32CR Expx2.F32.CR.Gen.cr]

/-- `mathri_expx2_p0`, without FMA, serves both ladders. -/
def expx2 : Fam where
  F := Expx2.expx264
  ladder := [prog Expx2.of64 Expx2.F64.P0.Gen.p0]
  ladderNoFma := [prog Expx2.of64 Expx2.F64.P0.Gen.p0]

/-- `mathri_expx2f_cr` in the directed modes. -/
def expx2fModes : CRMode32 :=
  ⟨Expx2.expx2f, .mk Expx2.expx2, fun _ => True, Expx2.of32CR Expx2.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Expx2.F32.CR.Gen.spec m).1 x hx,
    "Mathri.Special.Expx2.F32.CR.Gen.spec"⟩

/-- What the family registers. -/
def expx2Entries : Entries where
  fams := [expx2f, expx2]
  inFams := [⟨Expx2.expx2fIn, Expx2.of32In Expx2.F32.IN.Gen.certified⟩]
  crModes32 := [expx2fModes]
  anyModesIn := [Expx2.F32.IN.Gen.any]

end Mathri.Registry
