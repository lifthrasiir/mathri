/-
The registration of `expint_e1f` (docs/expint_e1f.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.ExpintE1.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `expint_e1f`: one program, with no FMA, for every accuracy on every target. It is proved in
round-to-nearest, which the C sets for the call. -/
def expintE1fFam : Fam where
  F := ExpintE1.expintE1f
  ladder := [prog ExpintE1.ofExpintE1f ExpintE1.F32.P0.Gen.p0]
  ladderNoFma := [prog ExpintE1.ofExpintE1f ExpintE1.F32.P0.Gen.p0]

/-- What this module registers. -/
def expintE1Entries : Entries where
  fams := [expintE1fFam]

end Mathri.Registry
