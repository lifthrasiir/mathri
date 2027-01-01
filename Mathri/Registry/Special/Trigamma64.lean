/-
The binary64 `trigamma` family (docs/trigamma.md); binary32 is in `Mathri.Registry.Special.Trigamma`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Trigamma.Promise64
public import Mathri.Special.Trigamma.F64.P0.Gen
public import Mathri.Special.Trigamma.F64.AnyMode.Inst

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
  -- what `mathri_trigamma_p0` tries outside round-to-nearest in scalar code on the Apple M4. It leaves three quarters of the `x` of
  -- every magnitude, too many for vectors, and elsewhere a change of the mode costs little
  tryModesOn := [(Trigamma.F64.AnyMode.Inst.altP0, ⟨[1], []⟩)]

end Mathri.Registry
