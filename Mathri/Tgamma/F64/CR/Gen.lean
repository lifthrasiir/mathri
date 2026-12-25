/-
`mathri_tgamma_cr` (docs/tgamma.md): the binary64 `tgamma`, correctly rounded to nearest, on the
axiom `Mathri.TMD.tgamma_tmd`, with FMA (`cr`) and without (`crNoFma`): the quick kernel
(`Mathri.Tgamma.tgQCrFn`) in front of the program for every input (`Mathri.Tgamma.tgCrFn`). No `fail`
node.
-/
module

public import Mathri.Tgamma.F64.CR.Fn
public import Mathri.Tgamma.Spec
public import Mathri.Tgamma.F64.CR.Spec
public import Mathri.Tgamma.F64.QuickFn
public import Mathri.Tgamma.F64.QuickOK

@[expose] public section

namespace Mathri.Tgamma.F64.CR.Gen

open Mathri.Tgamma Mathri.Lgamma Mathri.Lgamma.F64

/-- `mathri_tgamma_cr` with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgammaCR where
  fn := tgQCrFn nf QuickData.tgT (tgCrFn nf) (nm nf "gam64_tg_wide") (nm nf "gam64_tg_slow")
    "mathri_tgamma_cr"
  theorem_ := thm
  sound := tgQCr_spec nf F64.QuickOK.ok (tgCr_spec nf) _ _ _
  noFail := fun _ => IR.Exp.failsP_of_hasFail _ _ (tgQCr_nofail nf _ (tgCrProg_nofail nf) _ _ _) _

/-- `mathri_tgamma_cr` with FMA. -/
def cr : CertifiedTgammaCR := mk false "Mathri.Tgamma.F64.CR.Gen.cr"

/-- `mathri_tgamma_cr` without FMA. -/
def crNoFma : CertifiedTgammaCR := mk true "Mathri.Tgamma.F64.CR.Gen.crNoFma"

end Mathri.Tgamma.F64.CR.Gen
