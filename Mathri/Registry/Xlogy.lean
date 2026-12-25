/-
The certified programs of `xlogyf` and `xlogy`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Xlogy.Promise
public import Mathri.Xlogy.F32.P0.Gen
public import Mathri.Xlogy.F64.P0.Gen
public import Mathri.Xlogy.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

def xlogyf : Fam where
  F := Xlogy.xlogyf
  ladder := [prog Xlogy.ofXlogyf Xlogy.F32.P0.Gen.certified]
  ladderNoFma := [prog Xlogy.ofXlogyf Xlogy.F32.P0.Gen.noFma]

def xlogy : Fam where
  F := Xlogy.xlogy
  ladder := [prog Xlogy.ofXlogy Xlogy.F64.P2.Gen.certified,
    prog Xlogy.ofXlogy Xlogy.F64.P0.Gen.certified]
  ladderNoFma := [prog Xlogy.ofXlogy Xlogy.F64.P2.Gen.noFma,
    prog Xlogy.ofXlogy Xlogy.F64.P0.Gen.certified]

def xlogyEntries : Entries where
  fams := [xlogyf, xlogy]

end Mathri.Registry
