/-
The `sincf` and `sinc` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sinc.Promise
public import Mathri.Special.Sinc.F32.P0.Gen
public import Mathri.Special.Sinc.F32.P0.NoFma
public import Mathri.Special.Sinc.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sincf_*`. -/
def sincf : Fam where
  F := Sinc.sincf
  ladder := [prog Sinc.ofSincf Sinc.F32.P0.Gen.certified]
  ladderNoFma := [prog Sinc.ofSincf Sinc.F32.P0.NoFma.certified]

/-- `mathri_sinc_*`: one program, with no FMA. -/
def sinc : Fam where
  F := Sinc.sinc
  ladder := [prog Sinc.ofSinc Sinc.F64.P0.Gen.certified]
  ladderNoFma := [prog Sinc.ofSinc Sinc.F64.P0.Gen.certified]

def sincEntries : Entries where
  fams := [sincf, sinc]

end Mathri.Registry
