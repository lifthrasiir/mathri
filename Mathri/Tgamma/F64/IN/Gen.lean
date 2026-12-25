/-
The interval version of the binary64 `tgamma`, on the axiom `Mathri.TMD.tgamma_tmd`:
`mathri_tgamma_in` with FMA and without, the quick kernel (`Mathri.Tgamma.tgQInFn`) in front of the
program for every input (`Mathri.Tgamma.tg64InFn`).
-/
module

public import Mathri.Tgamma.F64.IN.Fn
public import Mathri.Tgamma.Spec
public import Mathri.Tgamma.F64.IN.Spec
public import Mathri.Tgamma.F64.QuickFn
public import Mathri.Tgamma.F64.QuickOK

@[expose] public section

namespace Mathri.Tgamma.F64.IN.Gen

open Mathri.Tgamma Mathri.Lgamma Mathri.Lgamma.F64

/-- `mathri_tgamma_in` with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgammaIn where
  fn := tgQInFn nf QuickData.tgT (tg64InFn nf) (nm nf "gam64_tgin_wide")
    (nm nf "gam64_tgin_slow") "mathri_tgamma_in"
  theorem_ := thm
  sound := tgQIn_spec nf F64.QuickOK.ok (tgIn_spec nf) _ _ _

/-- `mathri_tgamma_in` with FMA. -/
def tgamma_in : CertifiedTgammaIn := mk false "Mathri.Tgamma.F64.IN.Gen.tgamma_in"

/-- `mathri_tgamma_in` without FMA. -/
def tgamma_inNoFma : CertifiedTgammaIn := mk true "Mathri.Tgamma.F64.IN.Gen.tgamma_inNoFma"

end Mathri.Tgamma.F64.IN.Gen
