/-
The certified programs of `entrf` and `entr`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Entr.Promise
public import Mathri.Special.Entr.F32.P0.Gen
public import Mathri.Special.Entr.F64.P0.Gen
public import Mathri.Special.Entr.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def entrf : Fam where
  F := Entr.entrf
  ladder := [prog Entr.ofEntrf Entr.F32.P0.Gen.certified]
  ladderNoFma := [prog Entr.ofEntrf Entr.F32.P0.Gen.noFma]

def entr : Fam where
  F := Entr.entr
  ladder := [prog Entr.ofEntr Entr.F64.P2.Gen.certified,
    prog Entr.ofEntr Entr.F64.P0.Gen.certified]
  ladderNoFma := [prog Entr.ofEntr Entr.F64.P2.Gen.noFma,
    prog Entr.ofEntr Entr.F64.P0.Gen.certified]

def entrEntries : Entries where
  fams := [entrf, entr]

end Mathri.Registry
