/-
The registration of `siluf` and `silu`, `silu x = x/(1 + e^-x)` (`Mathri.Registry.Base`): the
correctly rounded binary32 program, which has no FMA and rounds in every mode by itself, its interval
version, and the binary64 program.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Silu.F32.CR.Gen
public import Mathri.Special.Silu.F32.IN.Gen
public import Mathri.Special.Silu.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def siluf : Fam where
  F := Silu.siluf
  ladder := [prog Silu.ofSilufCR Silu.F32.CR.Gen.cr]
  ladderNoFma := [prog Silu.ofSilufCR Silu.F32.CR.Gen.cr]

/-- `siluf_cr` in the directed modes, with FMA and without: one program. -/
def silufModes : CRMode32 :=
  ⟨Silu.siluf, .mk Silu.silu, fun _ => True, Silu.ofSilufCR Silu.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢; exact Silu.F32.CR.Gen.isRound m x hx hf,
    "Mathri.Special.Silu.F32.CR.Gen.spec"⟩

/-- The binary64 `silu`: one program, without FMA. -/
def silu : Fam where
  F := Silu.silu64
  ladder := [prog Silu.ofSilu Silu.F64.P3.Gen.p3]
  ladderNoFma := [prog Silu.ofSilu Silu.F64.P3.Gen.p3]
  minP := 3

def siluEntries : Entries where
  fams := [siluf, silu]
  inFams := [⟨Silu.silufIn, Silu.ofSilufIn Silu.F32.IN.Gen.certified⟩]
  crModes32 := [silufModes]
  anyModesIn := [Silu.F32.IN.Gen.any]

end Mathri.Registry
