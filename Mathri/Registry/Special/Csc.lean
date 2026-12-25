/-
The registration of `cscf` and `csc` (`Mathri.Registry.Base`), each one program without FMA for both
ladders. `cscf` is correctly rounded in round-to-nearest, and its directed modes take the interval
version; `csc` is within one ulp.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Csc.Promise
public import Mathri.Special.Csc.F32.IN.Gen
public import Mathri.Special.Csc.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def cscf : Fam where
  F := Csc.cscf
  ladder := [prog Csc.ofCscfCR Csc.F32.CR.Gen.certified]
  ladderNoFma := [prog Csc.ofCscfCR Csc.F32.CR.Gen.certified]

def csc : Fam where
  F := Csc.csc
  ladder := [prog Csc.ofCsc Csc.F64.P0.Gen.certified]
  ladderNoFma := [prog Csc.ofCsc Csc.F64.P0.Gen.certified]

/-- `cscf` and `csc`. -/
def cscEntries : Entries where
  fams := [cscf, csc]
  inFams := [⟨Csc.cscfIn, Csc.ofCscfIn Csc.F32.IN.Gen.certified⟩]
  dirs32 := [⟨"cscf", .mk Mathri.Special.Csc.cscR, fun v => v ≠ 0, Csc.cscfIn, Csc.ofCscfIn Csc.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
