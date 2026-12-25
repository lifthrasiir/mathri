/-
`mathri_lgamma_p0` (docs/lgamma.md), within an ulp, with FMA (`p0`) and without (`p0NoFma`): the
quick kernel of `mathri_lgamma_cr` without its test, and out of its domain a logarithm where it is
enough, else the program for every input of `_cr`, whence the axiom `Mathri.TMD.lgamma_tmd`. Without it: `P0.GenFree`.
-/
module

public import Mathri.Lgamma.F64.CR.Gen
public import Mathri.Lgamma.F64.QuickFar
public import Mathri.Lgamma.F64.QuickFn
public import Mathri.Lgamma.F64.QuickOK
public import Mathri.Lgamma.Promise

@[expose] public section

namespace Mathri.Lgamma.F64.P0.Gen

open Mathri.Lgamma Mathri.Lgamma Mathri.Lgamma.F64.QuickData

/-- `mathri_lgamma_p0`, with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedLgamma where
  fn := lgQP0Fn nf lgT (lgFarFn nf (CR.Gen.slow nf) (nm nf "gam64_lg_slow")) (CR.Gen.slow nf)
    (nm nf "gam64_lg_far") (nm nf "gam64_lg_slow") "mathri_lgamma_p0"
  p := 0
  theorem_ := thm
  sound := lgQP0_spec nf F64.QuickOK.ok
    (lgFar_spec nf (lgammaSpec64_of_cr (CR.Gen.slow_spec nf) le_rfl) _)
    (lgammaSpec64_of_cr (CR.Gen.slow_spec nf) le_rfl) _ _ _

/-- `mathri_lgamma_p0` with FMA. -/
def p0 : CertifiedLgamma := mk false "Mathri.Lgamma.F64.P0.Gen.p0"

/-- `mathri_lgamma_p0` without FMA. -/
def p0NoFma : CertifiedLgamma := mk true "Mathri.Lgamma.F64.P0.Gen.p0NoFma"

end Mathri.Lgamma.F64.P0.Gen
