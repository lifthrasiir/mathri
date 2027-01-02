/-
The `sinhcf` and `sinhc` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sinhc.Promise
public import Mathri.Special.Sinhc.F32.P0.Gen
public import Mathri.Special.Sinhc.F32.CR.Gen
public import Mathri.Special.Sinhc.F32.IN.Gen
public import Mathri.Special.Sinhc.F32.IN.AnyMode
public import Mathri.Special.Sinhc.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sinhcf_*`. -/
def sinhcf : Fam where
  F := Sinhc.sinhcf
  ladder := [prog Sinhc.ofSinhcf Sinhc.F32.P0.Gen.certified,
    prog Sinhc.ofSinhcfCR Sinhc.F32.CR.Gen.certified]
  ladderNoFma := [prog Sinhc.ofSinhcf Sinhc.F32.P0.Gen.noFma,
    prog Sinhc.ofSinhcfCR Sinhc.F32.CR.Gen.certified]

/-- `mathri_sinhc_*`. -/
def sinhc : Fam where
  F := Sinhc.sinhc
  ladder := [prog Sinhc.ofSinhc Sinhc.F64.P0.Gen.certifiedFma]
  ladderNoFma := [prog Sinhc.ofSinhc Sinhc.F64.P0.Gen.certified]

def sinhcEntries : Entries where
  fams := [sinhcf, sinhc]
  inFams := [⟨Sinhc.sinhcfIn, Sinhc.ofSinhcfIn Sinhc.F32.IN.Gen.certified⟩]
  -- what `mathri_sinhcf_in` tries in the caller's mode outside round-to-nearest
  tryIns := [Sinhc.F32.IN.sinhcfTryIn]
  tryInsNoFma := [Sinhc.F32.IN.sinhcfTryInNoFma]
  dirs32 := [⟨"sinhcf", .mk Sinhc.sinhcR, fun _ => True, Sinhc.sinhcfIn,
    Sinhc.ofSinhcfIn Sinhc.F32.IN.Gen.certified,
    fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩]

end Mathri.Registry
