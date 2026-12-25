/-
The registration of `shif` (docs/shif.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Shi.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `shif`: one program, with no FMA, for every accuracy on every target. It is proved in
round-to-nearest, which the C sets for the call. -/
def shifFam : Fam where
  F := Shi.shif
  ladder := [prog Shi.ofShif Shi.F32.P0.Gen.p0]
  ladderNoFma := [prog Shi.ofShif Shi.F32.P0.Gen.p0]

/-- What this module registers. -/
def shiEntries : Entries where
  fams := [shifFam]

end Mathri.Registry
