/-
`mathri_lgamma_cr` (docs/lgamma.md): the binary64 `lgamma`, correctly rounded to nearest, with
FMA (`cr`) and without (`crNoFma`), on the axiom `Mathri.TMD.lgamma_tmd`: the quick kernel
(`Mathri.Lgamma.lgQCrFn`) in front of the program for every input (`slow`). No `fail` node.
-/
module

public import Mathri.Lgamma.F64.CR.Spec
public import Mathri.Lgamma.F64.QuickFn
public import Mathri.Lgamma.F64.QuickOK

@[expose] public section

namespace Mathri.Lgamma.F64.CR.Gen

open Mathri.Lgamma Mathri.IR Mathri.Lgamma.F64.QuickData

/-- The program for every input, without FMA when `nf`. -/
def slow (nf : Bool) : Fn1D := ⟨"mathri_lgamma_cr", lgCrProg nf⟩

theorem slow_spec (nf : Bool) : LgammaSpec64CR (slow nf).run := by
  rw [show (slow nf).run = lgCrW nf from funext fun x => lgCrProg_eval nf x]
  exact lgCrW_spec nf

/-- The certificate, without FMA when `nf`. -/
def mk (nf : Bool) (thm : String) : CertifiedLgammaCR where
  fn := lgQCrFn nf lgT (slow nf) (nm nf "gam64_lg_wide") (nm nf "gam64_lg_slow") "mathri_lgamma_cr"
  theorem_ := thm
  sound := lgQCr_spec nf F64.QuickOK.ok (slow_spec nf) _ _ _
  noFail := fun _ => Exp.failsP_of_hasFail _ _ (lgQCr_nofail nf _ (lgCrProg_nofail nf) _ _ _) _

/-- `mathri_lgamma_cr`. -/
def cr : CertifiedLgammaCR := mk false "Mathri.Lgamma.F64.CR.Gen.cr"

/-- `mathri_lgamma_cr` without FMA. -/
def crNoFma : CertifiedLgammaCR := mk true "Mathri.Lgamma.F64.CR.Gen.crNoFma"

end Mathri.Lgamma.F64.CR.Gen
