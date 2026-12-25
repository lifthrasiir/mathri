/-
`mathri_hypotf_p20`, the binary32 `hypot` within `2^20` ulp (`Mathri.Hypot.F32.hypotfP20_spec`):
`α·max(|x|, |y|) + β·min(|x|, |y|)` in binary32 (`Mathri.Hypot.F32.abK`) inside the shell of
`Mathri.Hypot.F32.Fn`.
-/
module

public import Mathri.Hypot.F32.P20.Fn

@[expose] public section

namespace Mathri.Hypot.F32.P20.Gen

open Mathri.IR Mathri.Hypot.F32 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR : Exp KCtx .f32 :=
  -- c: [c, wy, wx, y, x]
  .note (.rem "hypot within 2^20 ulp: alpha*max(|x|, |y|) + beta*min(|x|, |y|).") <|
  .let_ "c" (.ult (v# 1) (v# 0))
  -- h: [h, c, wy, wx, …]
  (.let_ "h" (.ite (v# 0) (v# 1) (v# 2))
  -- l: [l, h, c, wy, wx, …]
  (.let_ "l" (.ite (v# 1) (v# 3) (v# 2))
    (.add (.mul (.f32 wAlphaF) (.ofBits (v# 1)))
      (.mul (.f32 wBetaF) (.ofBits (clampIR wClampP20 (v# 0) (v# 1)))))))

private theorem kerIR_eval (x y : Binary32) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = abK x y := by
  unfold kerIR clampIR abK clampW hiW loW lineF32
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

/-- The program. -/
def fn : Fn2 := ⟨"mathri_hypotf_p20", hShellIR kerIR⟩

private theorem fn_run : fn.run = hypotfP20 := by
  funext x y
  rw [Fn2.run, show fn.body = hShellIR kerIR from rfl]
  exact hShellIR_run kerIR_eval x y

theorem fn_spec : HypotSpec32 fn.run 20 := by rw [fn_run]; exact hypotfP20_spec

/-- Within `2^20` ulp. -/
def certified : CertifiedHypotf where
  fn := fn
  p := 20
  theorem_ := "Mathri.Hypot.F32.hypotfP20_spec"
  sound := fn_spec

end Mathri.Hypot.F32.P20.Gen
