/-
`mathri_tgamma_p0` (docs/tgamma.md), within an ulp, with FMA (`p0`) and without (`p0NoFma`), on no
axiom but Lean's: the quick kernel of `mathri_tgamma_cr` without its test, and out of its domain
`P0.GenFree`.
-/
module

public import Mathri.Tgamma.F64.P0.GenFree
public import Mathri.Tgamma.F64.QuickFn
public import Mathri.Tgamma.F64.QuickOK
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F64.P0.Gen

open Mathri.Tgamma Mathri.Lgamma Mathri.Lgamma.F64

/-- `mathri_tgamma_p0`, with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgamma where
  fn := tgQP0Fn nf QuickData.tgT (GenFree.ofNf nf).fn (nm nf "gam64_tg_free") "mathri_tgamma_p0"
  p := 0
  theorem_ := thm
  sound := tgQP0_spec nf F64.QuickOK.ok (GenFree.ofNf_spec nf) _ _

/-- `mathri_tgamma_p0` with FMA. -/
def p0 : CertifiedTgamma := mk false "Mathri.Tgamma.F64.P0.Gen.p0"

/-- `mathri_tgamma_p0` without FMA. -/
def p0NoFma : CertifiedTgamma := mk true "Mathri.Tgamma.F64.P0.Gen.p0NoFma"

end Mathri.Tgamma.F64.P0.Gen
