/-
`mathri_tgamma_p3` (docs/tgamma.md), within `2^3` ulp, with FMA (`p3`) and without (`p3NoFma`): the
cells of `mathri_tgamma_cr` in plain binary64 (`Mathri.Tgamma.tgP3Fn`), and out of their domain
`1/x` near zero and else the program for every input of `_cr`, whence the axiom `Mathri.TMD.tgamma_tmd`.
-/
module

public import Mathri.Tgamma.F64.CR.Spec
public import Mathri.Tgamma.F64.P3.Fn
public import Mathri.Tgamma.F64.P3.OK
public import Mathri.Tgamma.F64.QuickFar
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F64.P3.Gen

open Mathri.Tgamma Mathri.Lgamma Mathri.Lgamma.F64

theorem far_spec (nf : Bool) :
    TgammaSpec64 (tgFarFn (tgCrFn nf) (nm nf "gam64_tg_slow")).run 3 :=
  have h := tgFar_spec (tgammaSpec64_of_cr (tgCr_spec nf) le_rfl) _
  ⟨fun x fx r => close64_mono (h.1 x fx r) (by norm_num), h.2⟩

/-- `mathri_tgamma_p3`, with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgamma where
  fn := tgP3Fn nf QuickData.tgT (tgFarFn (tgCrFn nf) (nm nf "gam64_tg_slow"))
    (nm nf "gam64_tg_far") "mathri_tgamma_p3"
  p := 3
  theorem_ := thm
  sound := tgP3_spec nf F64.P3.OK.ok (far_spec nf) _ _

/-- `mathri_tgamma_p3` with FMA. -/
def p3 : CertifiedTgamma := mk false "Mathri.Tgamma.F64.P3.Gen.p3"

/-- `mathri_tgamma_p3` without FMA. -/
def p3NoFma : CertifiedTgamma := mk true "Mathri.Tgamma.F64.P3.Gen.p3NoFma"

end Mathri.Tgamma.F64.P3.Gen
