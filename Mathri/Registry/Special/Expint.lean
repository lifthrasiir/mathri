/-
The registration of `expintf` (docs/expintf.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Expint.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `expintf`: one program, with no FMA, for every accuracy on every target. It is proved in
round-to-nearest, which the C sets for the call. -/
def expintfFam : Fam where
  F := Expint.expintf
  ladder := [prog Expint.ofExpintf Expint.F32.P0.Gen.p0]
  ladderNoFma := [prog Expint.ofExpintf Expint.F32.P0.Gen.p0]

/-- What this module registers. -/
def expintEntries : Entries where
  fams := [expintfFam]

end Mathri.Registry
