/-
`mathri_sinhc_p3`: the binary64 `sinh(x)/x` within 8 ulp, from the bodies of the FMA-free `mathri_sinh_p0` and
`mathri_cosh_p0`, with no axiom. It has no FMA, so that it serves both kinds of targets.
-/
module

public import Mathri.Sinhc.F64.Fn
public import Mathri.Sinh.F64.NoFma.Fn
public import Mathri.Sinh.F64.SinhSpec
public import Mathri.Sinh.F64.Spec
public import Mathri.Exp.F64.Inst
import Mathri.F64.Dekker

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Sinhc.F64.P3.Gen

open Mathri.Sinh Mathri.Exp Mathri.F64

/-- The kernel of `exp` without FMA keeps what the paths of `sinh` and `cosh` need. -/
theorem ker_good : ChKerGood (efnKer64 Mathri.Exp.F64.Inst.En) := fun _ hx hl hhi =>
  efnKer64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN hx hl hhi

/-- Dekker's square gives the square's exact error. -/
theorem sq_good : SqGood dkE := by
  intro t ft h1 h4
  obtain ⟨-, fd, -, vd⟩ := dk_spec ft (le_trans (by norm_num) h1) (le_trans h4 (by norm_num))
  exact ⟨fd, by rw [vd, sq]⟩

/-- `sinh` within an ulp, without FMA: the program of `mathri_sinh_p0` there. -/
def sinhFn : Mathri.IR.Fn1D := nfSinhFn64 Mathri.Exp.F64.Inst.En "mathri_sinh_p0"

/-- `cosh` within an ulp, without FMA: the program of `mathri_cosh_p0` there. -/
def coshFn : Mathri.IR.Fn1D := nfCoshFn64 Mathri.Exp.F64.Inst.En "mathri_cosh_p0"

theorem sinhFn_spec : SinhSpec64 sinhFn.run 0 := by
  rw [show sinhFn.run = _ from funext (nfSinhFn64_run Mathri.Exp.F64.Inst.En _)]
  exact sinhK_spec ker_good sq_good

theorem coshFn_spec : CoshSpec64 coshFn.run 0 := by
  rw [show coshFn.run = _ from funext (nfCoshFn64_run Mathri.Exp.F64.Inst.En _)]
  exact coshK_spec ker_good sq_good

/-- The certified function. -/
def certified : CertifiedSinhc64 where
  fn := shdFn "mathri_sinhc_p3" "sinh_p0_nf_frame" "cosh_p0_nf_frame" sinhFn coshFn
  p := 3
  theorem_ := "Mathri.Sinhc.F64.P3.Gen.certified"
  sound := shdFn_spec sinhFn_spec coshFn_spec _ _ _

end Mathri.Sinhc.F64.P3.Gen
