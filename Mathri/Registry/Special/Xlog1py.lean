/-
The certified programs of `xlog1pyf` and `xlog1py`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Xlog1py.Promise
public import Mathri.Special.Xlog1py.F32.P0.Gen
public import Mathri.Special.Xlog1py.F64.P0.Gen
public import Mathri.Special.Xlog1py.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def xlog1pyf : Fam where
  F := Xlog1py.xlog1pyf
  ladder := [prog Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Gen.certified]
  ladderNoFma := [prog Xlog1py.ofXlog1pyf Xlog1py.F32.P0.Gen.noFma]

def xlog1py : Fam where
  F := Xlog1py.xlog1py
  ladder := [prog Xlog1py.ofXlog1py Xlog1py.F64.P2.Gen.certified,
    prog Xlog1py.ofXlog1py Xlog1py.F64.P0.Gen.certified]
  ladderNoFma := [prog Xlog1py.ofXlog1py Xlog1py.F64.P2.Gen.noFma,
    prog Xlog1py.ofXlog1py Xlog1py.F64.P0.Gen.certified]

def xlog1pyEntries : Entries where
  fams := [xlog1pyf, xlog1py]

end Mathri.Registry
