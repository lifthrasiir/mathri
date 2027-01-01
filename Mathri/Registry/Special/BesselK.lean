/-
The registration of `k0f`, `k1f`, `k2f`, `k0ef`, `k1ef` and, in binary64, of `k0`, `k1`, `k2`, `k0e`, `k1e` (docs/besselk.md). Outside round-to-nearest
the binary32 ones run the faithful program in the caller's mode.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BesselK.Promise
public import Mathri.Special.BesselK.F32.P0.Inst
public import Mathri.Special.BesselK.F32.P0.Any
public import Mathri.Special.BesselK.F64.Promise
public import Mathri.Special.BesselK.F64.P0.Inst
public import Mathri.Special.BesselK.F64.AnyMode.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_k0f_*`. -/
def k0f : Fam where
  F := BesselK.k0f
  ladder := [prog BesselK.ofK0f BesselK.F32.P0.Inst.k0f_p0]
  ladderNoFma := [prog BesselK.ofK0f BesselK.F32.P0.Inst.k0f_p0NoFma]
  work := [prog BesselK.ofK0f (BesselK.F32.P0.Any.k0fCert true)]
  workNoFma := [prog BesselK.ofK0f (BesselK.F32.P0.Any.k0fCert false)]

/-- `mathri_k1f_*`. -/
def k1f : Fam where
  F := BesselK.k1f
  ladder := [prog BesselK.ofK1f BesselK.F32.P0.Inst.k1f_p0]
  ladderNoFma := [prog BesselK.ofK1f BesselK.F32.P0.Inst.k1f_p0NoFma]
  work := [prog BesselK.ofK1f (BesselK.F32.P0.Any.k1fCert true)]
  workNoFma := [prog BesselK.ofK1f (BesselK.F32.P0.Any.k1fCert false)]

/-- `mathri_k2f_*`. -/
def k2f : Fam where
  F := BesselK.k2f
  ladder := [prog BesselK.ofK2f BesselK.F32.P0.Inst.k2f_p0]
  ladderNoFma := [prog BesselK.ofK2f BesselK.F32.P0.Inst.k2f_p0NoFma]
  work := [prog BesselK.ofK2f (BesselK.F32.P0.Any.k2fCert true)]
  workNoFma := [prog BesselK.ofK2f (BesselK.F32.P0.Any.k2fCert false)]

/-- `mathri_k0ef_*`. -/
def k0ef : Fam where
  F := BesselK.k0ef
  ladder := [prog BesselK.ofK0ef BesselK.F32.P0.Inst.k0ef_p0]
  ladderNoFma := [prog BesselK.ofK0ef BesselK.F32.P0.Inst.k0ef_p0NoFma]
  work := [prog BesselK.ofK0ef (BesselK.F32.P0.Any.k0efCert true)]
  workNoFma := [prog BesselK.ofK0ef (BesselK.F32.P0.Any.k0efCert false)]

/-- `mathri_k1ef_*`. -/
def k1ef : Fam where
  F := BesselK.k1ef
  ladder := [prog BesselK.ofK1ef BesselK.F32.P0.Inst.k1ef_p0]
  ladderNoFma := [prog BesselK.ofK1ef BesselK.F32.P0.Inst.k1ef_p0NoFma]
  work := [prog BesselK.ofK1ef (BesselK.F32.P0.Any.k1efCert true)]
  workNoFma := [prog BesselK.ofK1ef (BesselK.F32.P0.Any.k1efCert false)]

/-- `mathri_k0_*`. -/
def k0 : Fam where
  F := BesselK.F64.k0
  ladder := [prog BesselK.F64.ofK0 BesselK.F64.P0.Inst.k0_p0]
  ladderNoFma := [prog BesselK.F64.ofK0 BesselK.F64.P0.Inst.k0_p0NoFma]

/-- `mathri_k1_*`. -/
def k1 : Fam where
  F := BesselK.F64.k1
  ladder := [prog BesselK.F64.ofK1 BesselK.F64.P0.Inst.k1_p0]
  ladderNoFma := [prog BesselK.F64.ofK1 BesselK.F64.P0.Inst.k1_p0NoFma]

/-- `mathri_k2_*`. -/
def k2 : Fam where
  F := BesselK.F64.k2
  ladder := [prog BesselK.F64.ofK2 BesselK.F64.P0.Inst.k2_p0]
  ladderNoFma := [prog BesselK.F64.ofK2 BesselK.F64.P0.Inst.k2_p0NoFma]

/-- `mathri_k0e_*`. -/
def k0e : Fam where
  F := BesselK.F64.k0e
  ladder := [prog BesselK.F64.ofK0e BesselK.F64.P0.Inst.k0e_p0]
  ladderNoFma := [prog BesselK.F64.ofK0e BesselK.F64.P0.Inst.k0e_p0NoFma]

/-- `mathri_k1e_*`. -/
def k1e : Fam where
  F := BesselK.F64.k1e
  ladder := [prog BesselK.F64.ofK1e BesselK.F64.P0.Inst.k1e_p0]
  ladderNoFma := [prog BesselK.F64.ofK1e BesselK.F64.P0.Inst.k1e_p0NoFma]

def besselKEntries : Entries where
  fams := [k0f, k1f, k2f, k0ef, k1ef, k0, k1, k2, k0e, k1e]
  -- what the binary32 `p0` programs run outside round-to-nearest
  anyModes32 := [BesselK.F32.P0.Any.k0fAlt true, BesselK.F32.P0.Any.k1fAlt true,
    BesselK.F32.P0.Any.k2fAlt true, BesselK.F32.P0.Any.k0efAlt true,
    BesselK.F32.P0.Any.k1efAlt true]
  anyModes32NoFma := [BesselK.F32.P0.Any.k0fAlt false, BesselK.F32.P0.Any.k1fAlt false,
    BesselK.F32.P0.Any.k2fAlt false, BesselK.F32.P0.Any.k0efAlt false,
    BesselK.F32.P0.Any.k1efAlt false]
  altModes32 := [BesselK.F32.P0.Any.k0fAltFma, BesselK.F32.P0.Any.k1fAltFma,
    BesselK.F32.P0.Any.k2fAltFma, BesselK.F32.P0.Any.k0efAltFma,
    BesselK.F32.P0.Any.k1efAltFma]
  altModes32NoFma := [BesselK.F32.P0.Any.k0fAltNoFma, BesselK.F32.P0.Any.k1fAltNoFma,
    BesselK.F32.P0.Any.k2fAltNoFma, BesselK.F32.P0.Any.k0efAltNoFma,
    BesselK.F32.P0.Any.k1efAltNoFma]
  -- what the binary64 ones run there first, without a change of the mode
  tryModes := [BesselK.F64.AnyMode.k0Try, BesselK.F64.AnyMode.k1Try, BesselK.F64.AnyMode.k0eTry, BesselK.F64.AnyMode.k1eTry]

end Mathri.Registry
