/-
The registration of `i0f` and `i1f` (docs/besseli.md): every accuracy runs the faithful program.
-/
module

public import Mathri.Registry.Base
public import Mathri.BesselI.Promise
public import Mathri.BesselI.F32.P0.Inst

@[expose] public section

namespace Mathri.Registry

/-- `mathri_i0f_*`. -/
def i0f : Fam where
  F := BesselI.i0f
  ladder := [prog BesselI.ofI0f BesselI.F32.P0.Inst.i0f_p0]
  ladderNoFma := [prog BesselI.ofI0f BesselI.F32.P0.Inst.i0f_p0NoFma]

/-- `mathri_i1f_*`. -/
def i1f : Fam where
  F := BesselI.i1f
  ladder := [prog BesselI.ofI1f BesselI.F32.P0.Inst.i1f_p0]
  ladderNoFma := [prog BesselI.ofI1f BesselI.F32.P0.Inst.i1f_p0NoFma]

def besselIEntries : Entries where
  fams := [i0f, i1f]

end Mathri.Registry
