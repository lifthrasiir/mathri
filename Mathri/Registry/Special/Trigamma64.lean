/-
The binary64 `trigamma` family (docs/trigamma.md); binary32 is in `Mathri.Registry.Special.Trigamma`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Trigamma.Promise64
public import Mathri.Special.Trigamma.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_trigamma_*`. -/
def trigamma : Fam where
  F := Trigamma.trigamma
  ladder := [prog Trigamma.ofTrigamma Trigamma.F64.P0.Gen.p0]
  ladderNoFma := [prog Trigamma.ofTrigamma Trigamma.F64.P0.Gen.p0NoFma]

def trigamma64Entries : Entries where
  fams := [trigamma]

end Mathri.Registry
