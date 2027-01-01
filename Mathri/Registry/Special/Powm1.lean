/-
The `powm1f` and `powm1` families (docs/powm1.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Powm1.Promise
public import Mathri.Special.Powm1.F32.P0.Gen
public import Mathri.Special.Powm1.F64.P0.Gen
public import Mathri.Special.Powm1.F32.P0.Any
public import Mathri.Special.Powm1.F64.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_powm1f_*`. -/
def powm1f : Fam where
  F := Powm1.powm1f
  ladder := [prog Powm1.ofPowm1f Powm1.F32.P0.Gen.p0]
  ladderNoFma := [prog Powm1.ofPowm1f Powm1.F32.P0.Gen.p0NoFma]
  work := [prog Powm1.ofPowm1f Powm1.F32.P0.Any.certified]
  workNoFma := [prog Powm1.ofPowm1f Powm1.F32.P0.Any.certified]

/-- `mathri_powm1_*`. -/
def powm1 : Fam where
  F := Powm1.powm1
  ladder := [prog Powm1.ofPowm1 Powm1.F64.P0.Gen.p0]
  ladderNoFma := [prog Powm1.ofPowm1 Powm1.F64.P0.Gen.p0NoFma]

def powm1Entries : Entries where
  fams := [powm1f, powm1]
  -- what `mathri_powm1f_p0` runs outside round-to-nearest
  anyModes32Of2 := [Powm1.F32.P0.Any.alt]
  altModes32Of2 := [Powm1.F32.P0.Any.altP0]
  altModes32Of2NoFma := [Powm1.F32.P0.Any.altP0NoFma]
  -- what `mathri_powm1_p0` tries first there, with FMA
  tryModes := [Powm1.F64.P0.Any.alt]

end Mathri.Registry
