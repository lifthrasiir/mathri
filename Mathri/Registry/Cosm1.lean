/-
The `cosm1f` family (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Cosm1.Promise
public import Mathri.Cosm1.F32.P0.Gen
public import Mathri.Cosm1.F32.P0.NoFma

@[expose] public section

namespace Mathri.Registry

/-- `mathri_cosm1f_*`. -/
def cosm1f : Fam where
  F := Cosm1.cosm1f
  ladder := [prog Cosm1.ofCosm1f Cosm1.F32.P0.Gen.certified]
  ladderNoFma := [prog Cosm1.ofCosm1f Cosm1.F32.P0.NoFma.certified]

def cosm1Entries : Entries where
  fams := [cosm1f]

end Mathri.Registry
