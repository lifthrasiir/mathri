/-
`mathri_tgamma_p3` (docs/tgamma.md), within `2^3` ulp, with FMA (`p3`) and without (`p3NoFma`): the
cells of `mathri_tgamma_cr` in plain binary64 (`Mathri.Tgamma.tgP3Fn`), and out of their domain the
program for every input of `_cr`, whence the axiom `Mathri.TMD.tgamma_tmd`.
-/
module

public import Mathri.Tgamma.F64.CR.Spec
public import Mathri.Tgamma.F64.P3.Fn
public import Mathri.Tgamma.F64.P3.OK
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F64.P3.Gen

open Mathri.Tgamma Mathri.Lgamma Mathri.Lgamma.F64

/-- `mathri_tgamma_p3`, with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgamma where
  fn := tgP3Fn nf QuickData.tgT (tgCrFn nf) (nm nf "gam64_tg_slow") "mathri_tgamma_p3"
  p := 3
  theorem_ := thm
  sound := tgP3_spec nf F64.P3.OK.ok (tgammaSpec64_of_cr (tgCr_spec nf) (by norm_num)) _ _

/-- `mathri_tgamma_p3` with FMA. -/
def p3 : CertifiedTgamma := mk false "Mathri.Tgamma.F64.P3.Gen.p3"

/-- `mathri_tgamma_p3` without FMA. -/
def p3NoFma : CertifiedTgamma := mk true "Mathri.Tgamma.F64.P3.Gen.p3NoFma"

end Mathri.Tgamma.F64.P3.Gen
