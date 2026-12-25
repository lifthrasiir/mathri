/-
The registration of `npdff` and `npdf` (docs/npdf.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Npdf.F32.IN.Gen
public import Mathri.Special.Npdf.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_npdff_cr` rounds correctly in every mode without FMA: it serves both ladders and every
accuracy. -/
def npdff : Fam where
  F := Npdf.npdff
  ladder := [prog Npdf.of32CR Npdf.F32.CR.Gen.cr]
  ladderNoFma := [prog Npdf.of32CR Npdf.F32.CR.Gen.cr]

/-- `mathri_npdf_p0`, without FMA, serves both ladders. -/
def npdf : Fam where
  F := Npdf.npdf64
  ladder := [prog Npdf.of64 Npdf.F64.P0.Gen.p0]
  ladderNoFma := [prog Npdf.of64 Npdf.F64.P0.Gen.p0]

/-- `mathri_npdff_cr` in the directed modes. -/
def npdffModes : CRMode32 :=
  ⟨Npdf.npdff, .mk Npdf.npdf, fun _ => True, Npdf.of32CR Npdf.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Npdf.F32.CR.Gen.spec m).1 x hx,
    "Mathri.Special.Npdf.F32.CR.Gen.spec"⟩

/-- What the family registers. -/
def npdfEntries : Entries where
  fams := [npdff, npdf]
  inFams := [⟨Npdf.npdffIn, Npdf.of32In Npdf.F32.IN.Gen.certified⟩]
  crModes32 := [npdffModes]
  anyModesIn := [Npdf.F32.IN.Gen.any]

end Mathri.Registry
