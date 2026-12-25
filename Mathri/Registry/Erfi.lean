/-
The registration of `erfif`, `erfi x = 2/√π·∫₀ˣ e^(t²) dt` (`Mathri.Registry.Base`): the correctly
rounded program, which has no FMA and rounds in every mode by itself, and its interval version.
-/
module

public import Mathri.Registry.Base
public import Mathri.Erfi.F32.CR.Gen
public import Mathri.Erfi.F32.IN.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri

def erfif : Fam where
  F := Erfi.erfif
  ladder := [prog Erfi.ofErfifCR Erfi.F32.CR.Gen.cr]
  ladderNoFma := [prog Erfi.ofErfifCR Erfi.F32.CR.Gen.cr]

/-- `erfif_cr` in the directed modes, with FMA and without: one program. -/
def erfifModes : CRMode32 :=
  ⟨Erfi.erfif, .mk Erfi.erfi, fun _ => True, Erfi.ofErfifCR Erfi.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢
      exact (Erfi.F32.CR.Gen.spec m).1 x hx fun h => hf (by rw [h, Erfi.erfi_zero]),
    "Mathri.Erfi.F32.CR.Gen.spec"⟩

def erfiEntries : Entries where
  fams := [erfif]
  inFams := [⟨Erfi.erfifIn, Erfi.ofErfifIn Erfi.F32.IN.Gen.certified⟩]
  crModes32 := [erfifModes]
  anyModesIn := [Erfi.F32.IN.Gen.any]

end Mathri.Registry
