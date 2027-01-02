/-
The registration of `cscf` and `csc` (`Mathri.Registry.Base`): `cscf` one program
with FMA and one without, `csc` one with FMA and one without. `cscf` is correctly rounded in round-to-nearest, and its directed modes take the interval
version; `csc` is within one ulp.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Csc.Promise
public import Mathri.Special.Csc.F32.IN.Gen
public import Mathri.Special.Csc.F32.IN.AnyMode
public import Mathri.Special.Csc.F64.P0.Gen
public import Mathri.Special.Csc.F64.AnyMode.NoFma
public import Mathri.Special.Csc.F64.AnyMode.Fma

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def cscf : Fam where
  F := Csc.cscf
  ladder := [prog Csc.ofCscfCR Csc.F32.CR.Gen.certified]
  ladderNoFma := [prog Csc.ofCscfCR Csc.F32.CR.Gen.noFma]

def csc : Fam where
  F := Csc.csc
  ladder := [prog Csc.ofCsc Csc.F64.P0.Gen.certified]
  ladderNoFma := [prog Csc.ofCsc Csc.F64.P0.Gen.noFma]

/-- `cscf` and `csc`. -/
def cscEntries : Entries where
  fams := [cscf, csc]
  -- what `mathri_csc_p0` runs outside round-to-nearest
  altModes64 := [Csc.F64.AnyMode.p0]
  altModes64NoFma := [Csc.F64.AnyMode.p0NoFma]
  inFams := [⟨Csc.cscfIn, { Csc.ofCscfIn Csc.F32.IN.Gen.certified with
    nf := some ⟨Csc.F32.IN.Gen.noFma.fn, Csc.F32.IN.Gen.noFma.theorem_, Csc.F32.IN.Gen.noFma.sound⟩ }⟩]
  -- what `mathri_cscf_in` tries in the caller's mode outside round-to-nearest
  tryIns := [Csc.F32.IN.AnyMode.tryIn]
  tryInsNoFma := [Csc.F32.IN.AnyMode.tryInNoFma]
  dirs32 := [⟨"cscf", .mk Mathri.Special.Csc.cscR, fun v => v ≠ 0, Csc.cscfIn, Csc.ofCscfIn Csc.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
