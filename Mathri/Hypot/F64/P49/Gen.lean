/-
`mathri_hypot_p49`, the binary64 `hypot` within `2^49` ulp (`Mathri.Hypot.F64.hypotP49_spec`):
`α·max(|x|, |y|) + β·min(|x|, |y|)` (`Mathri.Hypot.F64.abK`) inside the shell of
`Mathri.Hypot.F64.Fn`.
-/
import Mathri.Hypot.F64.P49.Fn

namespace Mathri.Hypot.F64.P49.Gen

open Mathri.IR Mathri.Hypot Mathri.Hypot.F64 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR : Exp KCtx .f64 :=
  -- a = |x|: [a, wy, wx, y, x]
  .let_ (.ofBits64 (.var (.succ .zero)))
  -- b = |y|: [b, a, wy, wx, y, x]
  (.let_ (.ofBits64 (.var (.succ .zero)))
  -- c = a < b: [c, b, a, …]
  (.let_ (.lt64 (.var (.succ .zero)) (.var .zero))
    (lineIR wAlpha wBeta
      (.ite (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero))))
      (.ite (.var .zero) (.var (.succ (.succ .zero))) (.var (.succ .zero))))))

theorem kerIR_eval (x y : Binary64) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = abK x y := by
  rfl

/-- The program. -/
def fn : Fn2D := ⟨"mathri_hypot_p49", hShellIR kerIR⟩

theorem fn_run : fn.run = hypotP49 := by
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
