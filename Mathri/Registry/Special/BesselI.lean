/-
The registration of `i0f` and `i1f` (docs/besseli.md): `_cr`, whose directed modes are the interval version's
(`dirs32`), and from `_p0` on the faithful program, which needs no axiom.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselI.Promise
public import Mathri.Special.BesselI.F32.P0.Inst
public import Mathri.Special.BesselI.F32.P0.Any
public import Mathri.Special.BesselI.F32.CR.Inst
public import Mathri.Special.BesselI.F32.IN.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_i0f_*`. -/
def i0f : Fam where
  F := BesselI.i0f
  ladder := [progV BesselI.ofI0f BesselI.F32.P0.Inst.i0f_p0 BesselI.F32.P0.Inst.i0f_p0Spmd, prog BesselI.ofI0fCR BesselI.F32.CR.Inst.i0f_cr]
  ladderNoFma := [progV BesselI.ofI0f BesselI.F32.P0.Inst.i0f_p0NoFma BesselI.F32.P0.Inst.i0f_p0SpmdNoFma,
    prog BesselI.ofI0fCR BesselI.F32.CR.Inst.i0f_crNoFma]
  work := [prog BesselI.ofI0f (BesselI.F32.P0.Any.i0Cert true)]
  workNoFma := [prog BesselI.ofI0f (BesselI.F32.P0.Any.i0Cert false)]

/-- `mathri_i1f_*`. -/
def i1f : Fam where
  F := BesselI.i1f
  ladder := [progV BesselI.ofI1f BesselI.F32.P0.Inst.i1f_p0 BesselI.F32.P0.Inst.i1f_p0Spmd, prog BesselI.ofI1fCR BesselI.F32.CR.Inst.i1f_cr]
  ladderNoFma := [progV BesselI.ofI1f BesselI.F32.P0.Inst.i1f_p0NoFma BesselI.F32.P0.Inst.i1f_p0SpmdNoFma,
    prog BesselI.ofI1fCR BesselI.F32.CR.Inst.i1f_crNoFma]
  work := [prog BesselI.ofI1f (BesselI.F32.P0.Any.i1Cert true)]
  workNoFma := [prog BesselI.ofI1f (BesselI.F32.P0.Any.i1Cert false)]

def besselIEntries : Entries where
  fams := [i0f, i1f]
  -- what `mathri_i0f_p0` and `mathri_i1f_p0` run outside round-to-nearest
  anyModes32 := [BesselI.F32.P0.Any.i0Alt true, BesselI.F32.P0.Any.i1Alt true]
  anyModes32NoFma := [BesselI.F32.P0.Any.i0Alt false, BesselI.F32.P0.Any.i1Alt false]
  altModes32 := [BesselI.F32.P0.Any.i0AltFma, BesselI.F32.P0.Any.i0AltSpmd, BesselI.F32.P0.Any.i1AltFma,
    BesselI.F32.P0.Any.i1AltSpmd]
  altModes32NoFma := [BesselI.F32.P0.Any.i0AltNoFma, BesselI.F32.P0.Any.i0AltSpmdNoFma, BesselI.F32.P0.Any.i1AltNoFma,
    BesselI.F32.P0.Any.i1AltSpmdNoFma]
  inFams := [
    ⟨BesselI.i0fIn, BesselI.ofI0fIn BesselI.F32.IN.Inst.i0f_in BesselI.F32.IN.Inst.i0f_inNoFma⟩,
    ⟨BesselI.i1fIn, BesselI.ofI1fIn BesselI.F32.IN.Inst.i1f_in BesselI.F32.IN.Inst.i1f_inNoFma⟩]
  inSpmd := [
    ⟨BesselI.i0fIn, ⟨BesselI.F32.IN.Inst.i0f_inSpmd.fn, BesselI.F32.IN.Inst.i0f_inSpmd.theorem_,
      BesselI.F32.IN.Inst.i0f_inSpmd.sound⟩⟩,
    ⟨BesselI.i1fIn, ⟨BesselI.F32.IN.Inst.i1f_inSpmd.fn, BesselI.F32.IN.Inst.i1f_inSpmd.theorem_,
      BesselI.F32.IN.Inst.i1f_inSpmd.sound⟩⟩]
  -- `mathri_i0f_in` and `mathri_i1f_in` keep the caller's mode
  anyModesIn := [BesselI.F32.IN.Inst.i0f_inAny, BesselI.F32.IN.Inst.i0f_inNoFmaAny, BesselI.F32.IN.Inst.i0f_inSpmdAny,
    BesselI.F32.IN.Inst.i1f_inAny, BesselI.F32.IN.Inst.i1f_inNoFmaAny, BesselI.F32.IN.Inst.i1f_inSpmdAny]
  dirs32 := [
    ⟨"i0f", .mk BesselI.i0R, fun _ => True, BesselI.i0fIn,
      BesselI.ofI0fIn BesselI.F32.IN.Inst.i0f_in BesselI.F32.IN.Inst.i0f_inNoFma,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
    ⟨"i1f", .mk BesselI.i1R, fun _ => True, BesselI.i1fIn,
      BesselI.ofI1fIn BesselI.F32.IN.Inst.i1f_in BesselI.F32.IN.Inst.i1f_inNoFma,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩]

end Mathri.Registry
