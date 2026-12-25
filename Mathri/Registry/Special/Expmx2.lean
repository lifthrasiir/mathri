/-
The registration of `expmx2f` and `expmx2` (docs/expmx2.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Expmx2.F32.IN.Gen
public import Mathri.Special.Expmx2.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_expmx2f_cr` rounds correctly in every mode without FMA: it serves both ladders and every
accuracy. -/
def expmx2f : Fam where
  F := Expmx2.expmx2f
  ladder := [prog Expmx2.of32CR Expmx2.F32.CR.Gen.cr]
  ladderNoFma := [prog Expmx2.of32CR Expmx2.F32.CR.Gen.cr]

/-- `mathri_expmx2_p0`, without FMA, serves both ladders. -/
def expmx2 : Fam where
  F := Expmx2.expmx264
  ladder := [prog Expmx2.of64 Expmx2.F64.P0.Gen.p0]
  ladderNoFma := [prog Expmx2.of64 Expmx2.F64.P0.Gen.p0]

/-- `mathri_expmx2f_cr` in the directed modes. -/
def expmx2fModes : CRMode32 :=
  ⟨Expmx2.expmx2f, .mk Expmx2.expmx2, fun _ => True, Expmx2.of32CR Expmx2.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Expmx2.F32.CR.Gen.spec m).1 x hx,
    "Mathri.Special.Expmx2.F32.CR.Gen.spec"⟩

/-- What the family registers. -/
def expmx2Entries : Entries where
  fams := [expmx2f, expmx2]
  inFams := [⟨Expmx2.expmx2fIn, Expmx2.of32In Expmx2.F32.IN.Gen.certified⟩]
  crModes32 := [expmx2fModes]
  anyModesIn := [Expmx2.F32.IN.Gen.any]

end Mathri.Registry
