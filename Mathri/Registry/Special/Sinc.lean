/-
The `sincf` and `sinc` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sinc.Promise
public import Mathri.Special.Sinc.F32.P0.Gen
public import Mathri.Special.Sinc.F32.P0.NoFma
public import Mathri.Special.Sinc.F32.P0.Any
public import Mathri.Special.Sinc.F64.P0.Gen
public import Mathri.Special.Sinc.F64.AnyMode.NoFma
public import Mathri.Special.Sinc.F64.AnyMode.Fma

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sincf_*`. -/
def sincf : Fam where
  F := Sinc.sincf
  ladder := [prog Sinc.ofSincf Sinc.F32.P0.Gen.certified]
  ladderNoFma := [prog Sinc.ofSincf Sinc.F32.P0.NoFma.certified]
  work := [prog Sinc.ofSincf Sinc.F32.P0.Any.certified]
  workNoFma := [prog Sinc.ofSincf Sinc.F32.P0.Any.noFma]

/-- `mathri_sinc_*`. -/
def sinc : Fam where
  F := Sinc.sinc
  ladder := [prog Sinc.ofSinc Sinc.F64.P0.Gen.certified]
  ladderNoFma := [prog Sinc.ofSinc Sinc.F64.P0.Gen.noFma]

def sincEntries : Entries where
  fams := [sincf, sinc]
  -- what `mathri_sinc_p0` runs outside round-to-nearest
  altModes64 := [Sinc.F64.AnyMode.p0]
  altModes64NoFma := [Sinc.F64.AnyMode.p0NoFma]
  -- what `mathri_sincf_p0` runs outside round-to-nearest
  anyModes32 := [Sinc.F32.P0.Any.alt]
  anyModes32NoFma := [Sinc.F32.P0.Any.altNf]
  altModes32 := [Sinc.F32.P0.Any.altFma]
  altModes32NoFma := [Sinc.F32.P0.Any.altNoFma]

end Mathri.Registry
