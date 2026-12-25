/-
The registration of `cscf` (`Mathri.Registry.Base`): one program without FMA, correctly rounded in
round-to-nearest, for both ladders; the directed modes take the interval version. No binary64.
-/
module

public import Mathri.Registry.Base
public import Mathri.Csc.Promise
public import Mathri.Csc.F32.IN.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri

def cscf : Fam where
  F := Csc.cscf
  ladder := [prog Csc.ofCscfCR Csc.F32.CR.Gen.certified]
  ladderNoFma := [prog Csc.ofCscfCR Csc.F32.CR.Gen.certified]

/-- `cscf`. -/
def cscEntries : Entries where
  fams := [cscf]
  inFams := [⟨Csc.cscfIn, Csc.ofCscfIn Csc.F32.IN.Gen.certified⟩]
  dirs32 := [⟨"cscf", .mk Mathri.Csc.cscR, fun v => v ≠ 0, Csc.cscfIn, Csc.ofCscfIn Csc.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
