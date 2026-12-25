/-
The `cosm1f` and `cosm1` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Cosm1.Promise
public import Mathri.Special.Cosm1.F32.P0.Gen
public import Mathri.Special.Cosm1.F32.P0.NoFma
public import Mathri.Special.Cosm1.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cosm1f_*`. -/
def cosm1f : Fam where
  F := Cosm1.cosm1f
  ladder := [prog Cosm1.ofCosm1f Cosm1.F32.P0.Gen.certified]
  ladderNoFma := [prog Cosm1.ofCosm1f Cosm1.F32.P0.NoFma.certified]

/-- `mathri_cosm1_*`: one program, with no FMA. -/
def cosm1 : Fam where
  F := Cosm1.cosm1
  ladder := [prog Cosm1.ofCosm1 Cosm1.F64.P0.Gen.certified]
  ladderNoFma := [prog Cosm1.ofCosm1 Cosm1.F64.P0.Gen.certified]

def cosm1Entries : Entries where
  fams := [cosm1f, cosm1]

end Mathri.Registry
