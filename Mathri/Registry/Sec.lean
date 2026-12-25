/-
The registration of `secf` (`Mathri.Registry.Base`): one program without FMA, correctly rounded in
round-to-nearest, for both ladders; the directed modes take the interval version. No binary64.
-/
module

public import Mathri.Registry.Base
public import Mathri.Sec.Promise
public import Mathri.Sec.F32.IN.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri

def secf : Fam where
  F := Sec.secf
  ladder := [prog Sec.ofSecfCR Sec.F32.CR.Gen.certified]
  ladderNoFma := [prog Sec.ofSecfCR Sec.F32.CR.Gen.certified]

/-- `secf`. -/
def secEntries : Entries where
  fams := [secf]
  inFams := [⟨Sec.secfIn, Sec.ofSecfIn Sec.F32.IN.Gen.certified⟩]
  dirs32 := [⟨"secf", .mk Mathri.Sec.secR, fun _ => True, Sec.secfIn, Sec.ofSecfIn Sec.F32.IN.Gen.certified,
    fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩]

end Mathri.Registry
