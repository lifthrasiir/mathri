/-
The FMA-free binary32 `atanf_p0`, `asinf_p0` and `acosf_p0` of round-to-nearest (`atanf_p0`,
`asinf_p0`, `acosf_p0` here), faithful there with no axiom; in the other modes the registry runs the
FMA-free programs of every mode (`mathri_<f>_p0_any`: `Mathri.Atan.F32.P0.Work.atanf_p0w`,
`Mathri.Atan.F32.Inst.asinf_p0w`, `acosf_p0w`) instead.

* `atanf_p0`: `Mathri.Atan.atanfFnN` around the polynomial of degree 9 of
  `Mathri.Atan.F32.P0.NoFma.AtPoly`.
* `asinf_p0`, `acosf_p0`: the shells of `Mathri.Atan.F32.AnyMode.Fn` around the FMA-free kernels on
  the square-root reduction (`Mathri.Atan.F32.P0.NoFma.SqFn`, within `2^-26` relatively,
  `Mathri.Atan.F32.P0.NoFma.SqKer`), rounded by the hardware's conversion.
-/
module

public import Mathri.Atan.F32.P0.NoFma.AtPoly
public import Mathri.Atan.F32.P0.NoFma.SqFn
public import Mathri.Atan.F32.AnyMode.Spec
public import Mathri.Atan.Spec
import Mathri.Atan.F32.P0.NoFma.SqKer
import Mathri.F32.LastRnd

@[expose] public section

namespace Mathri.Atan.F32.P0.NoFma

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `asinf` without FMA. -/
def asinfFnN (name : String) : Fn1 := ⟨name, asinfIRG nfAsinKIR .rnd⟩

/-- `acosf` without FMA. -/
def acosfFnN (name : String) : Fn1 := ⟨name, acosfIRG nfAcosKIR .rnd⟩

theorem asinfFnN_run (name : String) (x : Binary32) :
    (asinfFnN name).run x = asinfGW F64.rndF (sfAsinKG nfStep nfLast) x := by
  unfold Fn1.run asinfFnN asinfIRG
  simp only [Exp.eval, Exp.evalP, Env.get, nfAsinKIR_eval, decide_eq_true_eq]
  rfl

theorem acosfFnN_run (name : String) (x : Binary32) :
    (acosfFnN name).run x = acosfGW F64.rndF (sfAcosKG nfStep nfLast) x := by
  unfold Fn1.run acosfFnN acosfIRG
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  simp only [nfAcosKIR_eval]
  rfl

def atanf_p0 : CertifiedAtanf where
  fn := atanfFnN AtPoly.atPolyIR "mathri_atanf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.NoFma.atanf_p0"
  sound := AtPoly.spec _

def asinf_p0 : CertifiedAsinf where
  fn := asinfFnN "mathri_asinf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.NoFma.asinf_p0"
  sound := by
    rw [show (asinfFnN _).run = asinfGW F64.rndF (sfAsinKG nfStep nfLast) from
      funext (asinfFnN_run _)]
    exact asinfGW_faithful F32.rndF_near fun x hx h1 h12 => nfAsinK_spec hx h1 h12

def acosf_p0 : CertifiedAcosf where
  fn := acosfFnN "mathri_acosf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.NoFma.acosf_p0"
  sound := by
    rw [show (acosfFnN _).run = acosfGW F64.rndF (sfAcosKG nfStep nfLast) from
      funext (acosfFnN_run _)]
    exact acosfGW_faithful F32.rndF_near fun x hx h1 => nfAcosK_spec hx h1

end Mathri.Atan.F32.P0.NoFma
