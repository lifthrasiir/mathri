/-
The registration of `i0f` and `i1f` (docs/besseli.md): `_cr`, whose directed modes are the interval version's
(`dirs32`), and from `_p0` on the faithful program, which needs no axiom.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselI.Promise
public import Mathri.Special.BesselI.F32.P0.Inst
public import Mathri.Special.BesselI.F32.CR.Inst
public import Mathri.Special.BesselI.F32.IN.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_i0f_*`. -/
def i0f : Fam where
  F := BesselI.i0f
  ladder := [prog BesselI.ofI0f BesselI.F32.P0.Inst.i0f_p0, prog BesselI.ofI0fCR BesselI.F32.CR.Inst.i0f_cr]
  ladderNoFma := [prog BesselI.ofI0f BesselI.F32.P0.Inst.i0f_p0NoFma,
    prog BesselI.ofI0fCR BesselI.F32.CR.Inst.i0f_crNoFma]

/-- `mathri_i1f_*`. -/
def i1f : Fam where
  F := BesselI.i1f
  ladder := [prog BesselI.ofI1f BesselI.F32.P0.Inst.i1f_p0, prog BesselI.ofI1fCR BesselI.F32.CR.Inst.i1f_cr]
  ladderNoFma := [prog BesselI.ofI1f BesselI.F32.P0.Inst.i1f_p0NoFma,
    prog BesselI.ofI1fCR BesselI.F32.CR.Inst.i1f_crNoFma]

def besselIEntries : Entries where
  fams := [i0f, i1f]
  inFams := [
    ⟨BesselI.i0fIn, BesselI.ofI0fIn BesselI.F32.IN.Inst.i0f_in BesselI.F32.IN.Inst.i0f_inNoFma⟩,
    ⟨BesselI.i1fIn, BesselI.ofI1fIn BesselI.F32.IN.Inst.i1f_in BesselI.F32.IN.Inst.i1f_inNoFma⟩]
  dirs32 := [
    ⟨"i0f", .mk BesselI.i0R, fun _ => True, BesselI.i0fIn,
      BesselI.ofI0fIn BesselI.F32.IN.Inst.i0f_in BesselI.F32.IN.Inst.i0f_inNoFma,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
    ⟨"i1f", .mk BesselI.i1R, fun _ => True, BesselI.i1fIn,
      BesselI.ofI1fIn BesselI.F32.IN.Inst.i1f_in BesselI.F32.IN.Inst.i1f_inNoFma,
      fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩]

end Mathri.Registry
