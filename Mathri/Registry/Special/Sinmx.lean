/-
The `sinmxf` and `sinmx` families (docs/sinmx.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sinmx.Promise
public import Mathri.Special.Sinmx.F32.P0.Gen
public import Mathri.Special.Sinmx.F64.P0.Gen
public import Mathri.Special.Sinmx.F64.AnyMode.Inst
public import Mathri.Special.Sinmx.F32.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sinmxf_*`. -/
def sinmxf : Fam where
  F := Sinmx.sinmxf
  ladder := [prog Sinmx.ofSinmxf Sinmx.F32.P0.Gen.p0]
  ladderNoFma := [prog Sinmx.ofSinmxf Sinmx.F32.P0.Gen.p0NoFma]
  work := [prog Sinmx.ofSinmxf Sinmx.F32.P0.Any.certified]
  workNoFma := [prog Sinmx.ofSinmxf Sinmx.F32.P0.Any.noFma]

/-- `mathri_sinmx_*`. -/
def sinmx : Fam where
  F := Sinmx.sinmx
  ladder := [prog Sinmx.ofSinmx Sinmx.F64.P0.Gen.p0]
  ladderNoFma := [prog Sinmx.ofSinmx Sinmx.F64.P0.Gen.p0NoFma]

def sinmxEntries : Entries where
  fams := [sinmxf, sinmx]
  -- what `mathri_sinmxf_p0` runs outside round-to-nearest
  anyModes32 := [Sinmx.F32.P0.Any.alt]
  anyModes32NoFma := [Sinmx.F32.P0.Any.altNf]
  altModes32 := [Sinmx.F32.P0.Any.altP0]
  altModes32NoFma := [Sinmx.F32.P0.Any.altP0NoFma]
  -- what `mathri_sinmx_p0` with FMA tries outside round-to-nearest
  tryModes := [Sinmx.F64.AnyMode.p0]

end Mathri.Registry
