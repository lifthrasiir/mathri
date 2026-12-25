/-
The certified programs of `xlog1pyf`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Xlog1py.Promise
public import Mathri.Xlog1py.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

def xlog1pyf : Fam where
  F := Xlog1py.xlog1pyf
  ladder := [prog Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Gen.certified]
  ladderNoFma := [prog Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Gen.noFma]

def xlog1pyEntries : Entries where
  fams := [xlog1pyf]

end Mathri.Registry
