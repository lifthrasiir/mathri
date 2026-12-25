/-
The registration of `geluf`, `gelu x = x·Φ(x)` (`Mathri.Registry.Base`): the correctly rounded program,
which has no FMA and rounds in every mode by itself, and its interval version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Gelu.F32.CR.Gen
public import Mathri.Gelu.F32.IN.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri

def geluf : Fam where
  F := Gelu.geluf
  ladder := [prog Gelu.ofGelufCR Gelu.F32.CR.Gen.cr]
  ladderNoFma := [prog Gelu.ofGelufCR Gelu.F32.CR.Gen.cr]

/-- `geluf_cr` in the directed modes, with FMA and without: one program. -/
def gelufModes : CRMode32 :=
  ⟨Gelu.geluf, .mk Gelu.gelu, fun _ => True, Gelu.ofGelufCR Gelu.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢; exact Gelu.F32.CR.Gen.isRound m x hx hf,
    "Mathri.Gelu.F32.CR.Gen.spec"⟩

def geluEntries : Entries where
  fams := [geluf]
  inFams := [⟨Gelu.gelufIn, Gelu.ofGelufIn Gelu.F32.IN.Gen.certified⟩]
  crModes32 := [gelufModes]
  anyModesIn := [Gelu.F32.IN.Gen.any]

end Mathri.Registry
