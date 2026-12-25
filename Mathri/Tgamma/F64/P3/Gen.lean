/-
`mathri_tgamma_p3` (docs/tgamma.md), within `2^3` ulp, with FMA (`p3`) and without (`p3NoFma`), on no
axiom but Lean's: the cells of `mathri_tgamma_cr` in plain binary64 (`Mathri.Tgamma.tgP3Fn`), and out
of their domain `P0.GenFree`, the function of `mathri_tgamma_p0`.
-/
module

public import Mathri.Tgamma.F64.P0.GenFree
public import Mathri.Tgamma.F64.P3.Fn
public import Mathri.Tgamma.F64.P3.OK
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F64.P3.Gen

open Mathri.Tgamma Mathri.Lgamma Mathri.Lgamma.F64

theorem free_spec (nf : Bool) : TgammaSpec64 (P0.GenFree.ofNf nf).fn.run 3 :=
  have h := P0.GenFree.ofNf_spec nf
  ⟨fun x fx r => close64_mono (h.1 x fx r) (by norm_num), h.2⟩

/-- `mathri_tgamma_p3`, with FMA (`nf = false`) or without. -/
def mk (nf : Bool) (thm : String) : CertifiedTgamma where
  fn := tgP3Fn nf QuickData.tgT (P0.GenFree.ofNf nf).fn (nm nf "gam64_tg_free") "mathri_tgamma_p3"
  p := 3
  theorem_ := thm
  sound := tgP3_spec nf F64.P3.OK.ok (free_spec nf) _ _

/-- `mathri_tgamma_p3` with FMA. -/
def p3 : CertifiedTgamma := mk false "Mathri.Tgamma.F64.P3.Gen.p3"

/-- `mathri_tgamma_p3` without FMA. -/
def p3NoFma : CertifiedTgamma := mk true "Mathri.Tgamma.F64.P3.Gen.p3NoFma"

end Mathri.Tgamma.F64.P3.Gen
