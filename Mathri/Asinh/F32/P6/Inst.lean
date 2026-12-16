/-
`mathri_asinhf_p6`, `mathri_acoshf_p6` and `mathri_atanhf_p6`: within `2^6` ulp in
round-to-nearest with no axiom, in binary32 arithmetic with FMA and no table
(`Mathri.Asinh.F32.Pn.Fn`, the moderate tier): the log kernel of degree 6 of `logf_p6` (with a tighter check) and odd polynomials
(`√(2t)` times one for `acoshf`) below `1/4` (`5/4`), with `<f>_p0` on the other inputs. Outside
round-to-nearest they run `<f>_p0` (`MATHRI_RM_ALT`, `<f>_p6_any`), faithful in every mode.
-/
module

public import Mathri.Asinh.F32.Pn.Spec
public import Mathri.Asinh.F32.Pn.IR
public import Mathri.Asinh.F32.P6.Data
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.F32.P2.Inst
public import Mathri.Asinh.Promise

@[expose] public section

namespace Mathri.Asinh.F32.P6.Inst

open Mathri.Asinh Mathri.Asinh.F32.P0.Inst
open Mathri.Asinh.F32.P6.Data (W kerI asI acI atI)

def asinhf_p6 : CertifiedAsinhf where
  fn := ahAsinhFn W asinhf_p0.fn.body "mathri_asinhf_p6"
  p := 6
  theorem_ := "Mathri.Asinh.F32.P6.Inst.asinhf_p6"
  sound := by
    rw [show (ahAsinhFn W asinhf_p0.fn.body "mathri_asinhf_p6").run = ahAsinhF W asinhf_p0.fn.run from
      funext (ahAsinhFn_run W (fun _ => rfl) _)]
    exact ahAsinhF_spec (N := 6) kerI asI (by decide) (by norm_num) (by norm_num) (by unfold kerRel; norm_num) (by unfold kerRel; norm_num) (by norm_num) asinhf_p0.sound

/-- `asinhf_p6` in every rounding mode: `asinhf_p0` outside round-to-nearest. -/
theorem asinhf_p6_any (m : IR.Mode) : AsinhSpec32 (asinhf_p6.fn.runAlt asinhf_p0.fn m) 6 :=
  asinhf_alt _ _ asinhf_p0_any (by decide) m

def acoshf_p6 : CertifiedAcoshf where
  fn := ahAcoshFn W acoshf_p0.fn.body "mathri_acoshf_p6"
  p := 6
  theorem_ := "Mathri.Asinh.F32.P6.Inst.acoshf_p6"
  sound := by
    rw [show (ahAcoshFn W acoshf_p0.fn.body "mathri_acoshf_p6").run = ahAcoshF W acoshf_p0.fn.run from
      funext (ahAcoshFn_run W (fun _ => rfl) _)]
    exact ahAcoshF_spec (N := 6) kerI acI (by decide) (by norm_num) (by unfold kerRel; norm_num) (by unfold kerRel; norm_num) (by norm_num) (by norm_num) acoshf_p0.sound

/-- `acoshf_p6` in every rounding mode: `acoshf_p0` outside round-to-nearest. -/
theorem acoshf_p6_any (m : IR.Mode) : AcoshSpec32 (acoshf_p6.fn.runAlt acoshf_p0.fn m) 6 :=
  acoshf_alt _ _ acoshf_p0_any (by decide) m

def atanhf_p6 : CertifiedAtanhf where
  fn := ahAtanhFn W atanhf_p0.fn.body "mathri_atanhf_p6"
  p := 6
  theorem_ := "Mathri.Asinh.F32.P6.Inst.atanhf_p6"
  sound := by
    rw [show (ahAtanhFn W atanhf_p0.fn.body "mathri_atanhf_p6").run = ahAtanhF W atanhf_p0.fn.run from
      funext (ahAtanhFn_run W (fun _ => rfl) _)]
    exact ahAtanhF_spec (N := 6) kerI atI (by decide) (by norm_num) (by norm_num) (by unfold kerRel; norm_num) (by unfold kerRel; norm_num) (by norm_num) atanhf_p0.sound

/-- `atanhf_p6` in every rounding mode: `atanhf_p0` outside round-to-nearest. -/
theorem atanhf_p6_any (m : IR.Mode) : AtanhSpec32 (atanhf_p6.fn.runAlt atanhf_p0.fn m) 6 :=
  atanhf_alt _ _ atanhf_p0_any (by decide) m

end Mathri.Asinh.F32.P6.Inst
