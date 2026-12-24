/-
`mathri_lgamma_in` (docs/lgamma.md): the interval version of the binary64 `lgamma`, with FMA
(`lgamma_in`) and without (`lgamma_inNoFma`), on the axiom `Mathri.TMD.lgamma_tmd`. No `fail`
node is reached.
-/
module

public import Mathri.Lgamma.F64.IN.Spec

@[expose] public section

namespace Mathri.Lgamma.F64.IN.Gen

open Mathri.Lgamma Mathri.IR

/-- The program, without FMA when `nf`. -/
def fnOf (nf : Bool) : Fn1DI := ⟨"mathri_lgamma_in", lgInProg nf⟩

theorem run_eq (nf : Bool) : (fnOf nf).run = lgInW nf := by
  funext x
  unfold Fn1DI.run Exp.eval fnOf
  dsimp only
  rw [lgInProg_eval]

/-- The certificate of `fnOf nf`. -/
def mk (nf : Bool) (thm : String) : CertifiedLgammaIn where
  fn := fnOf nf
  theorem_ := thm
  sound := by rw [run_eq]; exact lgInW_spec nf

/-- `mathri_lgamma_in`. -/
def lgamma_in : CertifiedLgammaIn := mk false "Mathri.Lgamma.F64.IN.Gen.lgamma_in"

/-- `mathri_lgamma_in` without FMA. -/
def lgamma_inNoFma : CertifiedLgammaIn := mk true "Mathri.Lgamma.F64.IN.Gen.lgamma_inNoFma"

end Mathri.Lgamma.F64.IN.Gen
