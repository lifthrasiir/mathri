/-
The `cosm1f` and `cosm1` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Cosm1.Promise
public import Mathri.Special.Cosm1.F32.P0.Gen
public import Mathri.Special.Cosm1.F32.P0.NoFma
public import Mathri.Special.Cosm1.F32.P0.Any
public import Mathri.Special.Cosm1.F64.P0.Gen
public import Mathri.Special.Cosm1.F64.P0.GenSpmd

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cosm1f_*`. -/
def cosm1f : Fam where
  F := Cosm1.cosm1f
  ladder := [prog Cosm1.ofCosm1f Cosm1.F32.P0.Gen.certified]
  ladderNoFma := [prog Cosm1.ofCosm1f Cosm1.F32.P0.NoFma.certified]
  work := [prog Cosm1.ofCosm1f Cosm1.F32.P0.Any.certified]
  workNoFma := [prog Cosm1.ofCosm1f Cosm1.F32.P0.Any.noFma]

/-- `mathri_cosm1_*`. -/
def cosm1 : Fam where
  F := Cosm1.cosm1
  -- the SPMD versions have Payne–Hanek in binary64 (docs/cosm1.md)
  ladder := [rungAt (.p 0) (prog Cosm1.ofCosm1 Cosm1.F64.P0.Gen.certified)
    (prog Cosm1.ofCosm1 Cosm1.F64.P0.GenSpmd.certified)]
  ladderNoFma := [prog Cosm1.ofCosm1 Cosm1.F64.P0.Gen.noFma]

def cosm1Entries : Entries where
  fams := [cosm1f, cosm1]
  -- what `mathri_cosm1f_p0` runs outside round-to-nearest
  anyModes32 := [Cosm1.F32.P0.Any.alt]
  anyModes32NoFma := [Cosm1.F32.P0.Any.altNf]
  altModes32 := [Cosm1.F32.P0.Any.altFma]
  altModes32NoFma := [Cosm1.F32.P0.Any.altNoFma]

end Mathri.Registry
