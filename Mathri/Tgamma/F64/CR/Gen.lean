/-
The correctly rounded binary64 `tgamma` (`Mathri.Tgamma.tgCrFn`), on the axiom
`Mathri.TMD.tgamma_tmd`: `mathri_tgamma_cr` with FMA and without. No `fail` node.
-/
module

public import Mathri.Tgamma.F64.CR.Fn
public import Mathri.Tgamma.Spec
public import Mathri.Tgamma.F64.CR.Spec

@[expose] public section

namespace Mathri.Tgamma.F64.CR.Gen

open Mathri.Tgamma

/-- `mathri_tgamma_cr` with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgammaCR where
  fn := tgCrFn nf
  theorem_ := thm
  sound := tgCr_spec nf
  noFail := tgCr_noFail nf

/-- `mathri_tgamma_cr` with FMA. -/
def cr : CertifiedTgammaCR := mk false "Mathri.Tgamma.F64.CR.Gen.cr"

/-- `mathri_tgamma_cr` without FMA. -/
def crNoFma : CertifiedTgammaCR := mk true "Mathri.Tgamma.F64.CR.Gen.crNoFma"

end Mathri.Tgamma.F64.CR.Gen
