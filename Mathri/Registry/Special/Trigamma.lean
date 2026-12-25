/-
The registration of `trigammaf` (`Mathri.Registry.Base`): one program without FMA, within one ulp for
`x > 0`, for both ladders.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Trigamma.Promise
public import Mathri.Special.Trigamma.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def trigammaf : Fam where
  F := Trigamma.trigammaf
  ladder := [prog Trigamma.ofTrigammaf Trigamma.F32.P0.Gen.certified]
  ladderNoFma := [prog Trigamma.ofTrigammaf Trigamma.F32.P0.Gen.certified]

/-- `trigammaf`. -/
def trigammaEntries : Entries where
  fams := [trigammaf]

end Mathri.Registry
