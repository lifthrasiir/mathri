/-
The binary32 `asinf` and `acosf` programs of round-to-nearest (`mathri_asinf_p0`,
`mathri_acosf_p0`): the shells of `Mathri.Atan.F32.AnyMode.Fn` (`asinfIRG`, `acosfIRG`) around the
kernels on the square-root reduction (`sfAsinKIR`, `sfAcosKIR`, within `2^-26` relatively,
`Mathri.Atan.F32.P0.SqKer`), rounded to binary32 by the hardware's conversion (`.rnd`). They are
faithful in round-to-nearest (`asinfFnR_faithful`, `acosfFnR_faithful`); in the other modes the
registry runs the programs of `Mathri.Atan.F32.AnyMode` instead (`MATHRI_RM_ALT`).
-/
module

public import Mathri.Atan.F32.AnyMode.Spec
public import Mathri.Atan.F32.P0.SqFn
import Mathri.Atan.F32.P0.SqKer

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `mathri_asinf_p0`. -/
def asinfFnR (name : String) : Fn1 := ⟨name, asinfIRG sfAsinKIR .rnd⟩

/-- `mathri_acosf_p0`. -/
def acosfFnR (name : String) : Fn1 := ⟨name, acosfIRG sfAcosKIR .rnd⟩

theorem asinfFnR_run (name : String) (x : Binary32) :
    (asinfFnR name).run x = asinfGW F64.rndF sfAsinK x := by
  unfold Fn1.run asinfFnR asinfIRG
  simp only [Exp.eval, Exp.evalP, Env.get, sfAsinKIR_eval, decide_eq_true_eq]
  rfl

theorem acosfFnR_run (name : String) (x : Binary32) :
    (acosfFnR name).run x = acosfGW F64.rndF sfAcosK x := by
  unfold Fn1.run acosfFnR acosfIRG
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  simp only [sfAcosKIR_eval]
  rfl

/-- **`mathri_asinf_p0` is faithful** in round-to-nearest, with no axiom. -/
theorem asinfFnR_faithful (name : String) : AsinSpec32 (asinfFnR name).run 0 := by
  rw [show (asinfFnR name).run = asinfGW F64.rndF sfAsinK from funext (asinfFnR_run name)]
  exact asinfGW_faithful (F32.rndF_near) fun x hx h1 h12 => sfAsinK_spec hx h1 h12

/-- **`mathri_acosf_p0` is faithful** in round-to-nearest, with no axiom. -/
theorem acosfFnR_faithful (name : String) : AcosSpec32 (acosfFnR name).run 0 := by
  rw [show (acosfFnR name).run = acosfGW F64.rndF sfAcosK from funext (acosfFnR_run name)]
  exact acosfGW_faithful (F32.rndF_near) fun x hx h1 => sfAcosK_spec hx h1

end Mathri.Atan
