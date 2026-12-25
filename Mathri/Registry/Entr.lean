/-
The certified programs of `entrf`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Entr.Promise
public import Mathri.Entr.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

def entrf : Fam where
  F := Entr.entrf
  ladder := [prog Entr.ofEntrf Entr.F32.P0.Gen.certified]
  ladderNoFma := [prog Entr.ofEntrf Entr.F32.P0.Gen.noFma]

def entrEntries : Entries where
  fams := [entrf]

end Mathri.Registry
