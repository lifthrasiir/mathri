/-
The certified programs of `xlogyf`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Xlogy.Promise
public import Mathri.Xlogy.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

def xlogyf : Fam where
  F := Xlogy.xlogyf
  ladder := [prog Xlogy.ofXlogyf Xlogy.F32.P0.Gen.certified]
  ladderNoFma := [prog Xlogy.ofXlogyf Xlogy.F32.P0.Gen.noFma]

def xlogyEntries : Entries where
  fams := [xlogyf]

end Mathri.Registry
