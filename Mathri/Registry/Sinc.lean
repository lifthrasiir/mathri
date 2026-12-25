/-
The `sincf` family (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Sinc.Promise
public import Mathri.Sinc.F32.P0.Gen
public import Mathri.Sinc.F32.P0.NoFma

@[expose] public section

namespace Mathri.Registry

/-- `mathri_sincf_*`. -/
def sincf : Fam where
  F := Sinc.sincf
  ladder := [prog Sinc.ofSincf Sinc.F32.P0.Gen.certified]
  ladderNoFma := [prog Sinc.ofSincf Sinc.F32.P0.NoFma.certified]

def sincEntries : Entries where
  fams := [sincf]

end Mathri.Registry
