/-
The `rcbrtf` and `rcbrt` families (docs/rcbrt.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Rcbrt.Promise
public import Mathri.Special.Rcbrt.F32.P0.Gen
public import Mathri.Special.Rcbrt.F64.P0.Gen
public import Mathri.Special.Rcbrt.F32.P0.Any
public import Mathri.Special.Rcbrt.F64.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_rcbrtf_*`. -/
def rcbrtf : Fam where
  F := Rcbrt.rcbrtf
  ladder := [prog Rcbrt.ofRcbrtf Rcbrt.F32.P0.Gen.p0]
  ladderNoFma := [prog Rcbrt.ofRcbrtf Rcbrt.F32.P0.Gen.p0NoFma]
  work := [prog Rcbrt.ofRcbrtf (Rcbrt.F32.P0.Any.certified true)]
  workNoFma := [prog Rcbrt.ofRcbrtf (Rcbrt.F32.P0.Any.certified false)]

/-- `mathri_rcbrt_*`. -/
def rcbrt : Fam where
  F := Rcbrt.rcbrt
  ladder := [prog Rcbrt.ofRcbrt Rcbrt.F64.P0.Gen.p0]
  ladderNoFma := [prog Rcbrt.ofRcbrt Rcbrt.F64.P0.Gen.p0NoFma]

def rcbrtEntries : Entries where
  fams := [rcbrtf, rcbrt]
  -- what `mathri_rcbrtf_p0` and `mathri_rcbrt_p0` run outside round-to-nearest
  anyModes32 := [Rcbrt.F32.P0.Any.any true]
  anyModes32NoFma := [Rcbrt.F32.P0.Any.any false]
  altModes32 := [Rcbrt.F32.P0.Any.alt]
  altModes32NoFma := [Rcbrt.F32.P0.Any.altNoFma]
  altModes64 := [Rcbrt.F64.P0.Any.alt]
  altModes64NoFma := [Rcbrt.F64.P0.Any.altNoFma]

end Mathri.Registry
