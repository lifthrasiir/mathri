/-
The interval version of the binary64 `tgamma` (`Mathri.Tgamma.tg64InFn`), on the axiom
`Mathri.TMD.tgamma_tmd`: `mathri_tgamma_in` with FMA and without. No `fail` node
(`Mathri.Tgamma.tgInProg_nofail`).
-/
module

public import Mathri.Tgamma.F64.IN.Fn
public import Mathri.Tgamma.Spec
public import Mathri.Tgamma.F64.IN.Spec

@[expose] public section

namespace Mathri.Tgamma.F64.IN.Gen

open Mathri.Tgamma

/-- `mathri_tgamma_in` with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgammaIn where
  fn := tg64InFn nf
  theorem_ := thm
  sound := tgIn_spec nf

/-- `mathri_tgamma_in` with FMA. -/
def tgamma_in : CertifiedTgammaIn := mk false "Mathri.Tgamma.F64.IN.Gen.tgamma_in"

/-- `mathri_tgamma_in` without FMA. -/
def tgamma_inNoFma : CertifiedTgammaIn := mk true "Mathri.Tgamma.F64.IN.Gen.tgamma_inNoFma"

end Mathri.Tgamma.F64.IN.Gen
