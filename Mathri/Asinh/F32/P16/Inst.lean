/-
`mathri_asinhf_p16`, `mathri_acoshf_p16` and `mathri_atanhf_p16`: within `2^16` ulp in
round-to-nearest with no axiom, in binary32 arithmetic with FMA and no table
(`Mathri.Asinh.F32.Pn.Fn`, the aggressive tier): a log kernel of degree 2, and `x` (`√(2(x - 1))` for `acoshf`) below `2^-6`, with `<f>_p0` on the other inputs. Outside
round-to-nearest they run `<f>_p0` (`MATHRI_RM_ALT`, `<f>_p16_any`), faithful in every mode.
-/
module

public import Mathri.Asinh.F32.Pn.Spec
public import Mathri.Asinh.F32.Pn.IR
public import Mathri.Asinh.F32.P16.Data
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.F32.P2.Inst
public import Mathri.Asinh.Promise

@[expose] public section

namespace Mathri.Asinh.F32.P16.Inst

open Mathri.Asinh Mathri.Asinh.F32.P0.Inst
open Mathri.Asinh.F32.P16.Data (W kerI asI acI atI)

def asinhf_p16 : CertifiedAsinhf where
  fn := agAsinhFn W asinhf_p0.fn.body "mathri_asinhf_p16"
  p := 16
  theorem_ := "Mathri.Asinh.F32.P16.Inst.asinhf_p16"
  sound := by
    rw [show (agAsinhFn W asinhf_p0.fn.body "mathri_asinhf_p16").run = agAsinhF W asinhf_p0.fn.run from
      funext (agAsinhFn_run W (fun _ => rfl) _)]
    exact agAsinhF_spec (N := 16) kerI asI (by norm_num) (by norm_num) (by unfold kerRel; norm_num) (by unfold kerRel; norm_num) (by norm_num) asinhf_p0.sound

/-- `asinhf_p16` in every rounding mode: `asinhf_p0` outside round-to-nearest. -/
theorem asinhf_p16_any (m : IR.Mode) : AsinhSpec32 (asinhf_p16.fn.runAlt asinhf_p0.fn m) 16 :=
  asinhf_alt _ _ asinhf_p0_any (by decide) m

def acoshf_p16 : CertifiedAcoshf where
  fn := agAcoshFn W acoshf_p0.fn.body "mathri_acoshf_p16"
  p := 16
  theorem_ := "Mathri.Asinh.F32.P16.Inst.acoshf_p16"
  sound := by
    rw [show (agAcoshFn W acoshf_p0.fn.body "mathri_acoshf_p16").run = agAcoshF W acoshf_p0.fn.run from
      funext (agAcoshFn_run W (fun _ => rfl) _)]
    exact agAcoshF_spec (N := 16) kerI acI (by norm_num) (by unfold kerRel; norm_num) (by unfold kerRel; norm_num) (by norm_num) (by norm_num) acoshf_p0.sound

/-- `acoshf_p16` in every rounding mode: `acoshf_p0` outside round-to-nearest. -/
theorem acoshf_p16_any (m : IR.Mode) : AcoshSpec32 (acoshf_p16.fn.runAlt acoshf_p0.fn m) 16 :=
  acoshf_alt _ _ acoshf_p0_any (by decide) m

def atanhf_p16 : CertifiedAtanhf where
  fn := agAtanhFn W atanhf_p0.fn.body "mathri_atanhf_p16"
  p := 16
  theorem_ := "Mathri.Asinh.F32.P16.Inst.atanhf_p16"
  sound := by
    rw [show (agAtanhFn W atanhf_p0.fn.body "mathri_atanhf_p16").run = agAtanhF W atanhf_p0.fn.run from
      funext (agAtanhFn_run W (fun _ => rfl) _)]
    exact agAtanhF_spec (N := 16) kerI atI (by norm_num) (by norm_num) (by unfold kerRel; norm_num) (by unfold kerRel; norm_num) (by norm_num) atanhf_p0.sound

/-- `atanhf_p16` in every rounding mode: `atanhf_p0` outside round-to-nearest. -/
theorem atanhf_p16_any (m : IR.Mode) : AtanhSpec32 (atanhf_p16.fn.runAlt atanhf_p0.fn m) 16 :=
  atanhf_alt _ _ atanhf_p0_any (by decide) m

end Mathri.Asinh.F32.P16.Inst
