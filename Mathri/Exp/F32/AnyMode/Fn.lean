/-
The binary32 exponential with its last rounding on the words (`efFnW`, `mathri_expf_p0`) in a
rounding mode `m`: the kernel `efKerM m` has every binary64 operation and the extension round in
`m`, the last rounding (`Mathri.F32.rndWF`) has no mode, and `efFnW_runM`: the program run in `m`
(`Mathri.IR.Fn1.runM`) is the model.
-/
module

public import Mathri.Exp.F32.Fn
public import Mathri.Exp2.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

section
variable (m : Mode)

/-- The binary64 kernel in the mode `m`. -/
def efKerM (E : EfWords) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let t := mul64M m xd (f64w E.wIH)
  let s := add64M m t (f64w wSH)
  let r := add64M m (sub64M m t (sub64M m s (f64w wSH))) (mul64M m xd (f64w E.wIL))
  e2CoreM m E.W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

end

private theorem efKerIR_evalM (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerM m E x := by
  simp only [efKerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- The program with its last rounding on the words, mode-independent: `mathri_expf_p0`. -/
def efFnW (E : EfWords) (name : String) : Fn1 :=
  ⟨name, e2IRGW wHiE32 wLoE32 (efKerIR E)⟩

/-- **The program in the mode `m` is the model.** -/
theorem efFnW_runM (m : Mode) (E : EfWords) (name : String) (x : Binary32) :
    (efFnW E name).runM m x = e2FGW wHiE32 wLoE32 (fun x => F32.rndWF (efKerM m E x)) x :=
  e2IRGW_evalM m wHiE32 wLoE32 (efKerIR_evalM m E) x

end Mathri.Exp
