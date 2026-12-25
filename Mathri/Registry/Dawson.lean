/-
The registration of `dawsonf` (docs/dawsonf.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Dawson.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

/-- `dawsonf`: one program, with no FMA, for every accuracy on every target. It is proved in
round-to-nearest, which the C sets for the call. -/
def dawsonfFam : Fam where
  F := Dawson.dawsonf
  ladder := [prog Dawson.ofDawsonf Dawson.F32.P0.Gen.p0]
  ladderNoFma := [prog Dawson.ofDawsonf Dawson.F32.P0.Gen.p0]

/-- What this module registers. -/
def dawsonEntries : Entries where
  fams := [dawsonfFam]

end Mathri.Registry
