/-
`mathri_hypotf_p20_d`, the binary32 `hypot` within `2^20` ulp (`Mathri.Hypot.F32.P20.D.hypotfP20_spec`):
`α·max(|x|, |y|) + β·min(|x|, |y|)` in binary64 (`Mathri.Hypot.F32.P20.D.abK`) inside the shell of
`Mathri.Hypot.F32.Fn`. The SPMD versions of `mathri_hypotf_p20` run it on x86 without FMA: the binary32
program compares the words of the arguments, and GCC splits a comparison of 256-bit integer vectors into
scalars there.
-/
module

public import Mathri.Hypot.F32.P20.DSpec

@[expose] public section

namespace Mathri.Hypot.F32.P20.GenD

open Mathri.IR Mathri.Hypot.F32 Mathri.Hypot.F32.P20.D Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR : Exp KCtx .f32 :=
  -- a: [a, wy, wx, y, x]
  .note (.rem "hypot within 2^20 ulp: alpha*max(|x|, |y|) + beta*min(|x|, |y|).") <|
  .let_ "a" (.abs (v# 3))
  -- b: [b, a, wy, wx, y, x]
  (.let_ "b" (.abs (v# 3))
  -- c: [c, b, a, …]
  (.let_ "c" (.lt (v# 1) (v# 0))
    (.rnd (.add64
      (.mul64 (.f64 wAlpha)
        (.ext (.ite (v# 0) (v# 1) (v# 2))))
      (.mul64 (.f64 wBeta)
        (.ext (.ite (v# 0) (v# 2) (v# 1))))))))

private theorem kerIR_eval (x y : Binary32) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = rndF (abK x y) := by
  rfl

/-- The program. -/
def fn : Fn2 := ⟨"mathri_hypotf_p20_d", hShellIR kerIR⟩

private theorem fn_run : fn.run = hypotfP20 := by
  funext x y
  rw [Fn2.run, show fn.body = hShellIR kerIR from rfl]
  exact hShellIR_run kerIR_eval x y

theorem fn_spec : HypotSpec32 fn.run 20 := by rw [fn_run]; exact hypotfP20_spec

/-- Within `2^20` ulp. -/
def certified : CertifiedHypotf where
  fn := fn
  p := 20
  theorem_ := "Mathri.Hypot.F32.P20.D.hypotfP20_spec"
  sound := fn_spec

end Mathri.Hypot.F32.P20.GenD
