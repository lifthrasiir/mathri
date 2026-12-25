/-
`mathri_hypot_p49`, the binary64 `hypot` within `2^49` ulp (`Mathri.Hypot.F64.hypotP49_spec`):
`α·max(|x|, |y|) + β·min(|x|, |y|)` (`Mathri.Hypot.F64.abK`) inside the shell of
`Mathri.Hypot.F64.Fn`.
-/
module

public import Mathri.Hypot.F64.P49.Fn

@[expose] public section

namespace Mathri.Hypot.F64.P49.Gen

open Mathri.IR Mathri.Hypot Mathri.Hypot.F64 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR : Exp KCtx .f64 :=
  -- a = |x|: [a, wy, wx, y, x]
  .note (.rem "alpha * max(|x|, |y|) + beta * min(|x|, |y|) approximates sqrt(x^2 + y^2).") <|
  .let_ "a" (.ofBits64 (v# 1))
  -- b = |y|: [b, a, wy, wx, y, x]
  (.let_ "b" (.ofBits64 (v# 1))
  -- c = a < b: [c, b, a, …]
  (.let_ "swap" (.lt64 (v# 1) (v# 0))
    (lineIR wAlpha wBeta
      (.ite (v# 0) (v# 1) (v# 2))
      (.ite (v# 0) (v# 2) (v# 1)))))

private theorem kerIR_eval (x y : Binary64) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = abK x y := by
  rfl

/-- The program. -/
def fn : Fn2D := ⟨"mathri_hypot_p49", hShellIR kerIR⟩

private theorem fn_run : fn.run = hypotP49 := by
  funext x y
  rw [Fn2D.run, show fn.body = hShellIR kerIR from rfl]
  exact hShellIR_run kerIR_eval x y

theorem fn_spec : HypotSpec64 fn.run 49 := by rw [fn_run]; exact hypotP49_spec

/-- Within `2^49` ulp. -/
def certified : CertifiedHypot where
  fn := fn
  p := 49
  theorem_ := "Mathri.Hypot.F64.hypotP49_spec"
  sound := fn_spec

end Mathri.Hypot.F64.P49.Gen
