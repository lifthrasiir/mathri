/-
The certified programs of `softmax2f`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Softmax2.Promise
public import Mathri.Softmax2.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

def softmax2f : Fam where
  F := Softmax2.softmax2f
  ladder := [prog Softmax2.ofSoftmax2f Softmax2.F32.P0.Gen.certified]
  ladderNoFma := [prog Softmax2.ofSoftmax2f Softmax2.F32.P0.Gen.noFma]

def softmax2Entries : Entries where
  fams := [softmax2f]

end Mathri.Registry
