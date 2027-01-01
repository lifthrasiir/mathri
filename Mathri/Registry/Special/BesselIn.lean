/-
The registration of `i0ef`, `i1ef`, `i2f` and, in binary64, of `i0`, `i1`, `i2`, `i0e`, `i1e` (docs/besselin.md). Outside round-to-nearest
the binary32 ones run the faithful program in the caller's mode.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselIn.Promise
public import Mathri.Special.BesselIn.F32.P0.Inst
public import Mathri.Special.BesselIn.F32.P0.Any
public import Mathri.Special.BesselIn.F64.Promise
public import Mathri.Special.BesselIn.F64.P0.Inst
public import Mathri.Special.BesselIn.F64.AnyMode.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_i0ef_*`. -/
def i0ef : Fam where
  F := BesselIn.i0ef
  ladder := [prog BesselIn.ofI0ef BesselIn.F32.P0.Inst.i0ef_p0]
  ladderNoFma := [prog BesselIn.ofI0ef BesselIn.F32.P0.Inst.i0ef_p0NoFma]
  work := [prog BesselIn.ofI0ef (BesselIn.F32.P0.Any.i0Cert true)]
  workNoFma := [prog BesselIn.ofI0ef (BesselIn.F32.P0.Any.i0Cert false)]

/-- `mathri_i1ef_*`. -/
def i1ef : Fam where
  F := BesselIn.i1ef
  ladder := [prog BesselIn.ofI1ef BesselIn.F32.P0.Inst.i1ef_p0]
  ladderNoFma := [prog BesselIn.ofI1ef BesselIn.F32.P0.Inst.i1ef_p0NoFma]
  work := [prog BesselIn.ofI1ef (BesselIn.F32.P0.Any.i1Cert true)]
  workNoFma := [prog BesselIn.ofI1ef (BesselIn.F32.P0.Any.i1Cert false)]

/-- `mathri_i2f_*`. -/
def i2f : Fam where
  F := BesselIn.i2f
  ladder := [prog BesselIn.ofI2f BesselIn.F32.P0.Inst.i2f_p0]
  ladderNoFma := [prog BesselIn.ofI2f BesselIn.F32.P0.Inst.i2f_p0NoFma]
  work := [prog BesselIn.ofI2f (BesselIn.F32.P0.Any.i2Cert true)]
  workNoFma := [prog BesselIn.ofI2f (BesselIn.F32.P0.Any.i2Cert false)]

/-- `mathri_i0_*`. -/
def i0 : Fam where
  F := BesselIn.F64.i0
  ladder := [prog BesselIn.F64.ofI0 BesselIn.F64.P0.Inst.i0_p0]
  ladderNoFma := [prog BesselIn.F64.ofI0 BesselIn.F64.P0.Inst.i0_p0NoFma]

/-- `mathri_i1_*`. -/
def i1 : Fam where
  F := BesselIn.F64.i1
  ladder := [prog BesselIn.F64.ofI1 BesselIn.F64.P0.Inst.i1_p0]
  ladderNoFma := [prog BesselIn.F64.ofI1 BesselIn.F64.P0.Inst.i1_p0NoFma]

/-- `mathri_i2_*`. -/
def i2 : Fam where
  F := BesselIn.F64.i2
  ladder := [prog BesselIn.F64.ofI2 BesselIn.F64.P0.Inst.i2_p0]
  ladderNoFma := [prog BesselIn.F64.ofI2 BesselIn.F64.P0.Inst.i2_p0NoFma]

/-- `mathri_i0e_*`. -/
def i0e : Fam where
  F := BesselIn.F64.i0e
  ladder := [prog BesselIn.F64.ofI0e BesselIn.F64.P0.Inst.i0e_p0]
  ladderNoFma := [prog BesselIn.F64.ofI0e BesselIn.F64.P0.Inst.i0e_p0NoFma]

/-- `mathri_i1e_*`. -/
def i1e : Fam where
  F := BesselIn.F64.i1e
  ladder := [prog BesselIn.F64.ofI1e BesselIn.F64.P0.Inst.i1e_p0]
  ladderNoFma := [prog BesselIn.F64.ofI1e BesselIn.F64.P0.Inst.i1e_p0NoFma]

def besselInEntries : Entries where
  fams := [i0ef, i1ef, i2f, i0, i1, i2, i0e, i1e]
  -- what `mathri_i0ef_p0`, `mathri_i1ef_p0` and `mathri_i2f_p0` run outside round-to-nearest
  anyModes32 := [BesselIn.F32.P0.Any.i0Alt true, BesselIn.F32.P0.Any.i1Alt true, BesselIn.F32.P0.Any.i2Alt true]
  anyModes32NoFma := [BesselIn.F32.P0.Any.i0Alt false, BesselIn.F32.P0.Any.i1Alt false,
    BesselIn.F32.P0.Any.i2Alt false]
  altModes32 := [BesselIn.F32.P0.Any.i0AltFma, BesselIn.F32.P0.Any.i1AltFma, BesselIn.F32.P0.Any.i2AltFma]
  altModes32NoFma := [BesselIn.F32.P0.Any.i0AltNoFma, BesselIn.F32.P0.Any.i1AltNoFma,
    BesselIn.F32.P0.Any.i2AltNoFma]
  -- what the binary64 programs with FMA run outside round-to-nearest
  tryModes := [BesselIn.F64.AnyMode.i0Try, BesselIn.F64.AnyMode.i1Try, BesselIn.F64.AnyMode.i2Try,
    BesselIn.F64.AnyMode.i0eTry, BesselIn.F64.AnyMode.i1eTry]

end Mathri.Registry
