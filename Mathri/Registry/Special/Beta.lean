/-
The `betaf` family (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Beta.Promise
public import Mathri.Special.Beta.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_betaf_*`: one program, with no FMA. -/
def betaf : Fam where
  F := Beta.betaf
  ladder := [prog Beta.ofBetaf Beta.F32.P0.Gen.certified]
  ladderNoFma := [prog Beta.ofBetaf Beta.F32.P0.Gen.certified]

def betaEntries : Entries where
  fams := [betaf]

end Mathri.Registry
