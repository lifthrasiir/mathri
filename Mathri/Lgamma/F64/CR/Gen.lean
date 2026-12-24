/-
`mathri_lgamma_cr` (docs/lgamma.md): the binary64 `lgamma`, correctly rounded to nearest, with
FMA (`cr`) and without (`crNoFma`), on the axiom `Mathri.TMD.lgamma_tmd`. No `fail` node is
reached.
-/
module

public import Mathri.Lgamma.F64.CR.Spec

@[expose] public section

namespace Mathri.Lgamma.F64.CR.Gen

open Mathri.Lgamma Mathri.IR

/-- The program, without FMA when `nf`. -/
def fnOf (nf : Bool) : Fn1D := ⟨"mathri_lgamma_cr", lgCrProg nf⟩

theorem run_eq (nf : Bool) : (fnOf nf).run = lgCrW nf :=
  funext fun x => lgCrProg_eval nf x

/-- The certificate of `fnOf nf`. -/
def mk (nf : Bool) (thm : String) : CertifiedLgammaCR where
  fn := fnOf nf
  theorem_ := thm
  sound := by rw [run_eq]; exact lgCrW_spec nf
  noFail := fun x => lgCrW_nofail nf x

/-- `mathri_lgamma_cr`. -/
def cr : CertifiedLgammaCR := mk false "Mathri.Lgamma.F64.CR.Gen.cr"

/-- `mathri_lgamma_cr` without FMA. -/
def crNoFma : CertifiedLgammaCR := mk true "Mathri.Lgamma.F64.CR.Gen.crNoFma"

end Mathri.Lgamma.F64.CR.Gen
