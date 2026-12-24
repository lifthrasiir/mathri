/-
The program of the correctly rounded binary32 `hypot` without FMA: the binary64 kernel of
`Mathri.Hypot.F32.CR.Kernel` inside the shell of `Mathri.Hypot.F32.Fn`; it runs as `hypotfCR`
(`crFn_run`). It is the FMA-free `mathri_hypotf_cr`, and the cold path of the one with FMA
(`Mathri.Hypot.F32.CR.Fast`).
-/
module

public import Mathri.Hypot.F32.CR.Spec

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`: `rnd(hk(ext |x|, ext |y|))`. -/
def crKerIR : Exp KCtx .f32 :=
  .rnd (hkCall (.ext (.abs (v# 3)))
    (.ext (.abs (v# 2))))

theorem crKerIR_eval (x y : Binary32) :
    crKerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = crKer x y := by
  simp only [crKerIR, Exp.evalP, hkCall_eval]
  rfl

/-- The program. -/
def crFn : Fn2 := ⟨"mathri_hypotf_cr", hShellIR crKerIR⟩

theorem crFn_run : crFn.run = hypotfCR := by
  funext x y
  rw [Fn2.run, show crFn.body = hShellIR crKerIR from rfl]
  exact hShellIR_run crKerIR_eval x y

end Mathri.Hypot.F32
