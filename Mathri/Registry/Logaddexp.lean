/-
The certified programs of `logaddexpf`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Logaddexp.Promise
public import Mathri.Logaddexp.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

def logaddexpf : Fam where
  F := Logaddexp.logaddexpf
  ladder := [prog Logaddexp.ofLogaddexpf Logaddexp.F32.P0.Gen.certified]
  ladderNoFma := [prog Logaddexp.ofLogaddexpf Logaddexp.F32.P0.Gen.noFma]

def logaddexpEntries : Entries where
  fams := [logaddexpf]

end Mathri.Registry
