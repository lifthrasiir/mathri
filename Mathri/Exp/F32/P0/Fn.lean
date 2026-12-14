/-
The binary32 exponential's `p0` programs, in a rounding mode `m`: the shell `Mathri.Exp2.e2IRGB`
(the last rounding `Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words in the
other modes) around the kernel with FMA (`efFnFma`, `mathri_expf_p0`: the reduction of `efKerIR`,
the core `Mathri.Exp2.e2CoreFmaIR`) or the FMA-free kernel (`efFnB`, its FMA-free variant).
`efFnFma_runM`, `efFnB_runM`: the program run in `m` is the model.
-/
module

public import Mathri.Exp.F32.AnyMode.Fn
public import Mathri.Exp2.F32.P0.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The kernel with FMA, in the context `[ux, x]`. -/
def efKerFmaIR (E : EfWords) : Exp [.u32, .f32] .f64 :=
  -- xd: [xd, ux, x]
  .let_ (.ext (v# 1))
  -- t: [t, xd, ux, x]
  (.let_ (.mul64 (v# 0) (.f64 E.wIH))
  -- s: [s, t, xd, ux, x]
  (.let_ (.add64 (v# 0) (.f64 wSH))
  -- r: [r, s, t, xd, ux, x]
  (.let_ (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.mul64 (v# 2) (.f64 E.wIL)))
  -- sb: [sb, r, s, t, xd, ux, x]
  (.let_ (.bits64 (v# 1)) (e2CoreFmaIR E.W)))))

/-- The binary64 kernel with FMA in the mode `m`. -/
def efKerFmaM (m : Mode) (E : EfWords) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let t := mul64M m xd (f64w E.wIH)
  let s := add64M m t (f64w wSH)
  let r := add64M m (sub64M m t (sub64M m s (f64w wSH))) (mul64M m xd (f64w E.wIL))
  e2CoreFmaM m E.W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

private theorem efKerFmaIR_evalM (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerFmaIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerFmaM m E x := by
  simp only [efKerFmaIR, Exp.evalM, Env.get, e2CoreFmaIR_evalM]
  rfl

private theorem efKerIR_evalM' (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerM m E x := by
  simp only [efKerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- The program with FMA: `mathri_expf_p0`. -/
def efFnFma (E : EfWords) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHiE32 wLoE32 (efKerFmaIR E)⟩

/-- The FMA-free program with the same last rounding: `mathri_expf_p0` without FMA. -/
def efFnB (E : EfWords) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHiE32 wLoE32 (efKerIR E)⟩

/-- **The program with FMA in the mode `m` is the model.** -/
theorem efFnFma_runM (m : Mode) (E : EfWords) (name : String) (x : Binary32) :
    (efFnFma E name).runM m x = e2FGW wHiE32 wLoE32 (fun x => F32.rndBF m (efKerFmaM m E x)) x :=
  e2IRGB_evalM m wHiE32 wLoE32 (efKerFmaIR_evalM m E) x

/-- **The FMA-free program in the mode `m` is the model.** -/
theorem efFnB_runM (m : Mode) (E : EfWords) (name : String) (x : Binary32) :
    (efFnB E name).runM m x = e2FGW wHiE32 wLoE32 (fun x => F32.rndBF m (efKerM m E x)) x :=
  e2IRGB_evalM m wHiE32 wLoE32 (efKerIR_evalM' m E) x

end Mathri.Exp
