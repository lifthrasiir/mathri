/-
`mathri_tgamma_p0` (docs/tgamma.md), within an ulp, with FMA (`p0`) and without (`p0NoFma`): the
quick kernel of `mathri_tgamma_cr` without its test, and out of its domain `1/x` near zero and else
the program for every input of `_cr`, whence the axiom `Mathri.TMD.tgamma_tmd`. Without it: `P0.GenFree`.
-/
module

public import Mathri.Tgamma.F64.CR.Spec
public import Mathri.Tgamma.F64.QuickFar
public import Mathri.Tgamma.F64.QuickFn
public import Mathri.Tgamma.F64.QuickOK
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F64.P0.Gen

open Mathri.Tgamma Mathri.Lgamma Mathri.Lgamma.F64

/-- `mathri_tgamma_p0`, with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgamma where
  fn := tgQP0Fn nf QuickData.tgT (tgFarFn (tgCrFn nf) (nm nf "gam64_tg_slow"))
    (nm nf "gam64_tg_far") "mathri_tgamma_p0"
  p := 0
  theorem_ := thm
  sound := tgQP0_spec nf F64.QuickOK.ok (tgFar_spec (tgammaSpec64_of_cr (tgCr_spec nf) le_rfl) _) _ _

/-- `mathri_tgamma_p0` with FMA. -/
def p0 : CertifiedTgamma := mk false "Mathri.Tgamma.F64.P0.Gen.p0"

/-- `mathri_tgamma_p0` without FMA. -/
def p0NoFma : CertifiedTgamma := mk true "Mathri.Tgamma.F64.P0.Gen.p0NoFma"

end Mathri.Tgamma.F64.P0.Gen
