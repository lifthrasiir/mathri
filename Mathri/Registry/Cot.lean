/-
The registration of `cotf` (`Mathri.Registry.Base`): one program without FMA, correctly rounded in
round-to-nearest, for both ladders; the directed modes take the interval version. No binary64.
-/
module

public import Mathri.Registry.Base
public import Mathri.Cot.Promise
public import Mathri.Cot.F32.IN.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri

def cotf : Fam where
  F := Cot.cotf
  ladder := [prog Cot.ofCotfCR Cot.F32.CR.Gen.certified]
  ladderNoFma := [prog Cot.ofCotfCR Cot.F32.CR.Gen.certified]

/-- `cotf`. -/
def cotEntries : Entries where
  fams := [cotf]
  inFams := [⟨Cot.cotfIn, Cot.ofCotfIn Cot.F32.IN.Gen.certified⟩]
  dirs32 := [⟨"cotf", .mk Real.cot, fun v => v ≠ 0, Cot.cotfIn, Cot.ofCotfIn Cot.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
