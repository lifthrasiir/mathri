/-
The registration of `cotf` and `cot` (`Mathri.Registry.Base`): `cotf` one program
with FMA and one without, `cot` two with FMA, in scalar code and in the SPMD versions, and one without. `cotf` is correctly rounded in round-to-nearest, and its directed modes take the interval
version; `cot` is within one ulp.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Cot.Promise
public import Mathri.Special.Cot.F32.IN.Gen
public import Mathri.Special.Cot.F32.IN.AnyMode
public import Mathri.Special.Cot.F64.P0.Gen
public import Mathri.Special.Cot.F64.P0.GenSpmd

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def cotf : Fam where
  F := Cot.cotf
  ladder := [prog Cot.ofCotfCR Cot.F32.CR.Gen.certified]
  ladderNoFma := [prog Cot.ofCotfCR Cot.F32.CR.Gen.noFma]

def cot : Fam where
  F := Cot.cot
  -- the SPMD versions have Payne–Hanek in binary64 (docs/cot.md)
  ladder := [rungAt (.p 0) (prog Cot.ofCot Cot.F64.P0.Gen.certified) (prog Cot.ofCot Cot.F64.P0.GenSpmd.certified)]
  ladderNoFma := [prog Cot.ofCot Cot.F64.P0.Gen.noFma]

/-- `cotf` and `cot`. -/
def cotEntries : Entries where
  fams := [cotf, cot]
  inFams := [⟨Cot.cotfIn, { Cot.ofCotfIn Cot.F32.IN.Gen.certified with
    nf := some ⟨Cot.F32.IN.Gen.noFma.fn, Cot.F32.IN.Gen.noFma.theorem_, Cot.F32.IN.Gen.noFma.sound⟩ }⟩]
  -- what `mathri_cotf_in` tries in the caller's mode outside round-to-nearest
  tryIns := [Cot.F32.IN.AnyMode.tryIn]
  tryInsNoFma := [Cot.F32.IN.AnyMode.tryInNoFma]
  dirs32 := [⟨"cotf", .mk Real.cot, fun v => v ≠ 0, Cot.cotfIn, Cot.ofCotfIn Cot.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
