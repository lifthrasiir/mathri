/-
The `digammaf` and `digamma` families (docs/digamma.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Digamma.Promise
public import Mathri.Special.Digamma.F32.P0.Gen
public import Mathri.Special.Digamma.F64.P0A.Gen
public import Mathri.Special.Digamma.F64.AnyMode.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_digammaf_*`. -/
def digammaf : Fam where
  F := Digamma.digammaf
  ladder := [prog Digamma.ofDigammaf Digamma.F32.P0.Gen.p0]
  ladderNoFma := [prog Digamma.ofDigammaf Digamma.F32.P0.Gen.p0NoFma]

/-- `mathri_digamma_*a`. -/
def digamma : Fam where
  F := Digamma.digamma
  ladder := [prog Digamma.ofDigamma Digamma.F64.P0A.Gen.p0]
  ladderNoFma := [prog Digamma.ofDigamma Digamma.F64.P0A.Gen.p0NoFma]
  unit := .amp

def digammaEntries : Entries where
  fams := [digammaf, digamma]
  -- what `mathri_digammaf_p0` and `mathri_digamma_p0a` try outside round-to-nearest
  tryModesN := [Digamma.F32.P0.Gen.altP0, Digamma.F64.AnyMode.Inst.altP0]
  tryModesNNoFma := [Digamma.F32.P0.Gen.altP0NoFma, Digamma.F64.AnyMode.Inst.altP0NoFma]

end Mathri.Registry
