/-
`mathri_lgamma_p0` (docs/lgamma.md), within an ulp, with FMA (`p0`) and without (`p0NoFma`), on no
axiom but Lean's: the quick kernel of `mathri_lgamma_cr` without its test, and `P0.GenFree` out of its
domain and, cold, beside the zeros of `lgamma`.
-/
module

public import Mathri.Lgamma.F64.P0.GenFree
public import Mathri.Lgamma.F64.QuickFn
public import Mathri.Lgamma.F64.QuickOK
public import Mathri.Lgamma.Promise

@[expose] public section

namespace Mathri.Lgamma.F64.P0.Gen

open Mathri.Lgamma

/-- `mathri_lgamma_p0`, with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedLgamma where
  fn := lgQP0Fn nf F64.QuickData.lgT (GenFree.ofNf nf).fn (GenFree.ofNf nf).fn (nm nf "gam64_lg_free")
    (nm nf "gam64_lg_freez") "mathri_lgamma_p0"
  p := 0
  theorem_ := thm
  sound := lgQP0_spec nf F64.QuickOK.ok (GenFree.ofNf_spec nf) (GenFree.ofNf_spec nf) _ _ _

/-- `mathri_lgamma_p0` with FMA. -/
def p0 : CertifiedLgamma := mk false "Mathri.Lgamma.F64.P0.Gen.p0"

/-- `mathri_lgamma_p0` without FMA. -/
def p0NoFma : CertifiedLgamma := mk true "Mathri.Lgamma.F64.P0.Gen.p0NoFma"

end Mathri.Lgamma.F64.P0.Gen
