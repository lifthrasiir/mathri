/-
`mathri_hypot_p45`, the binary64 `hypot` within `2^45` ulp (`Mathri.Hypot.F64.hypotP45_spec`):
the largest of four halved lines `αₖ/2·max(|x|, |y|) + βₖ/2·min(|x|, |y|)`, doubled
(`Mathri.Hypot.F64.k4K`), inside the shell of `Mathri.Hypot.F64.Fn`.
-/
import Mathri.Hypot.F64.P45.Spec

namespace Mathri.Hypot.F64.P45.Gen

open Mathri.IR Mathri.Hypot Mathri.Hypot.F64 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR : Exp KCtx .f64 :=
  -- a = |x|: [a, wy, wx, y, x]
  .let_ (.ofBits64 (.var (.succ .zero)))
  -- b = |y|: [b, a, wy, wx, y, x]
  (.let_ (.ofBits64 (.var (.succ .zero)))
  -- c = a < b: [c, b, a, …]
  (.let_ (.lt64 (.var (.succ .zero)) (.var .zero))
  -- M: [M, c, b, a, …]
  (.let_ (.ite (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero))))
  -- m: [m, M, c, b, a, …]
  (.let_ (.ite (.var (.succ .zero)) (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero))))
  -- the lines: [L0, m, M, …] up to [L3, L2, L1, L0, m, M, …], each through `opq64`: Clang's SLP
  -- vectorizer packs the four into vectors and doubles the latency
  (.let_ (.opq64 <| lineIR wHA0 wHB0 (.var (.succ .zero)) (.var .zero))
  (.let_ (.opq64 <| lineIR wHA1 wHB1 (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  (.let_ (.opq64 <| lineIR wHA2 wHB2 (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero))))
  (.let_ (.opq64 <| lineIR wHA3 wHB3 (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var (.succ (.succ (.succ .zero)))))
  -- [q01, L3, L2, L1, L0, …], then [q23, q01, …], then [k, q23, q01, …]
  (.let_ (maxIR (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero))))
  (.let_ (maxIR (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  (.let_ (maxIR (.var (.succ .zero)) (.var .zero))
    (.add64 (.var .zero) (.var .zero)))))))))))))

set_option maxRecDepth 8000 in
theorem kerIR_eval (x y : Binary64) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = k4K x y := by
  rfl

/-- The program. -/
def fn : Fn2D := ⟨"mathri_hypot_p45", hShellIR kerIR⟩

theorem fn_run : fn.run = hypotP45 := by
  funext x y
  rw [Fn2D.run, show fn.body = hShellIR kerIR from rfl]
  exact hShellIR_run kerIR_eval x y

theorem fn_spec : HypotSpec64 fn.run 45 := by rw [fn_run]; exact hypotP45_spec

/-- Within `2^45` ulp. -/
def certified : CertifiedHypot where
  fn := fn
  p := 45
  theorem_ := "Mathri.Hypot.F64.hypotP45_spec"
  sound := fn_spec

end Mathri.Hypot.F64.P45.Gen
