/-
The registration of `geluf` and `gelu`, `gelu x = x·Φ(x)` (`Mathri.Registry.Base`): the correctly
rounded binary32 program, which has no FMA and rounds in every mode by itself, its interval version,
and the binary64 program.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Gelu.F32.CR.Gen
public import Mathri.Special.Gelu.F32.IN.Gen
public import Mathri.Special.Gelu.F64.P5.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def geluf : Fam where
  F := Gelu.geluf
  ladder := [prog Gelu.ofGelufCR Gelu.F32.CR.Gen.cr]
  ladderNoFma := [prog Gelu.ofGelufCR Gelu.F32.CR.Gen.cr]

/-- `geluf_cr` in the directed modes, with FMA and without: one program. -/
def gelufModes : CRMode32 :=
  ⟨Gelu.geluf, .mk Gelu.gelu, fun _ => True, Gelu.ofGelufCR Gelu.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢; exact Gelu.F32.CR.Gen.isRound m x hx hf,
    "Mathri.Special.Gelu.F32.CR.Gen.spec"⟩

/-- The binary64 `gelu`: one program, without FMA. -/
def gelu : Fam where
  F := Gelu.gelu64
  ladder := [prog Gelu.ofGelu Gelu.F64.P5.Gen.p5]
  ladderNoFma := [prog Gelu.ofGelu Gelu.F64.P5.Gen.p5]
  minP := 5

def geluEntries : Entries where
  fams := [geluf, gelu]
  inFams := [⟨Gelu.gelufIn, Gelu.ofGelufIn Gelu.F32.IN.Gen.certified⟩]
  crModes32 := [gelufModes]
  anyModesIn := [Gelu.F32.IN.Gen.any]

end Mathri.Registry
