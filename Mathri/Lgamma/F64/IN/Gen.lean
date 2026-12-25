/-
`mathri_lgamma_in` (docs/lgamma.md): the interval version of the binary64 `lgamma`, with FMA
(`lgamma_in`) and without (`lgamma_inNoFma`), on the axiom `Mathri.TMD.lgamma_tmd`: the
quick kernel (`Mathri.Lgamma.lgQInFn`) in front of the program for every input (`slow`).
-/
module

public import Mathri.Lgamma.F64.IN.Spec
public import Mathri.Lgamma.F64.IN.Quick
public import Mathri.Lgamma.F64.QuickFn
public import Mathri.Lgamma.F64.QuickOK

@[expose] public section

namespace Mathri.Lgamma.F64.IN.Gen

open Mathri.Lgamma Mathri.IR Mathri.Lgamma.F64.QuickData

/-- The program for every input, without FMA when `nf`. -/
def slow (nf : Bool) : Fn1DI := ⟨"mathri_lgamma_in", lgInProg nf⟩

theorem slow_spec (nf : Bool) : LgammaSpec64In (slow nf).run := by
  have e : (slow nf).run = lgInW nf := by
    funext x
    unfold Fn1DI.run Exp.eval slow
    dsimp only
    rw [lgInProg_eval]
  rw [e]
  exact lgInW_spec nf

/-- The certificate, without FMA when `nf`. -/
def mk (nf : Bool) (thm : String) : CertifiedLgammaIn where
  fn := lgQInFn nf lgT (slow nf) (nm nf "gam64_lgin_wide") (nm nf "gam64_lgin_slow")
    "mathri_lgamma_in"
  theorem_ := thm
  sound := lgQIn_spec nf F64.QuickOK.ok (slow_spec nf) _ _ _

/-- `mathri_lgamma_in`. -/
def lgamma_in : CertifiedLgammaIn := mk false "Mathri.Lgamma.F64.IN.Gen.lgamma_in"

/-- `mathri_lgamma_in` without FMA. -/
def lgamma_inNoFma : CertifiedLgammaIn := mk true "Mathri.Lgamma.F64.IN.Gen.lgamma_inNoFma"

end Mathri.Lgamma.F64.IN.Gen
