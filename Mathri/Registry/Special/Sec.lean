/-
The registration of `secf` and `sec` (`Mathri.Registry.Base`): `secf` one program without FMA for both
ladders, `sec` one with FMA and one without. `secf` is correctly rounded in round-to-nearest, and its directed modes take the interval
version; `sec` is within one ulp.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sec.Promise
public import Mathri.Special.Sec.F32.IN.Gen
public import Mathri.Special.Sec.F64.P0.Gen
public import Mathri.Special.Sec.F64.AnyMode.NoFma
public import Mathri.Special.Sec.F64.AnyMode.Fma

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def secf : Fam where
  F := Sec.secf
  ladder := [prog Sec.ofSecfCR Sec.F32.CR.Gen.certified]
  ladderNoFma := [prog Sec.ofSecfCR Sec.F32.CR.Gen.certified]

def sec : Fam where
  F := Sec.sec
  ladder := [prog Sec.ofSec Sec.F64.P0.Gen.certified]
  ladderNoFma := [prog Sec.ofSec Sec.F64.P0.Gen.noFma]

/-- `secf` and `sec`. -/
def secEntries : Entries where
  fams := [secf, sec]
  -- what `mathri_sec_p0` runs outside round-to-nearest
  altModes64 := [Sec.F64.AnyMode.p0]
  altModes64NoFma := [Sec.F64.AnyMode.p0NoFma]
  inFams := [⟨Sec.secfIn, Sec.ofSecfIn Sec.F32.IN.Gen.certified⟩]
  dirs32 := [⟨"secf", .mk Mathri.Special.Sec.secR, fun _ => True, Sec.secfIn, Sec.ofSecfIn Sec.F32.IN.Gen.certified,
    fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩]

end Mathri.Registry
