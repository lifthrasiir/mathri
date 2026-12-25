/-
`mathri_hypot_p45`, the binary64 `hypot` within `2^45` ulp (`Mathri.Hypot.F64.hypotP45_spec`):
the largest of four halved lines `αₖ/2·max(|x|, |y|) + βₖ/2·min(|x|, |y|)`, doubled
(`Mathri.Hypot.F64.k4K`), inside the shell of `Mathri.Hypot.F64.Fn`.
-/
module

public import Mathri.Hypot.F64.P45.Spec

@[expose] public section

namespace Mathri.Hypot.F64.P45.Gen

open Mathri.IR Mathri.Hypot Mathri.Hypot.F64 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR : Exp KCtx .f64 :=
  -- a = |x|: [a, wy, wx, y, x]
  .note (.rem "M = max(|x|, |y|), m = min(|x|, |y|).") <|
  .let_ "a" (.ofBits64 (v# 1))
  -- b = |y|: [b, a, wy, wx, y, x]
  (.let_ "b" (.ofBits64 (v# 1))
  -- c = a < b: [c, b, a, …]
  (.let_ "swap" (.lt64 (v# 1) (v# 0))
  -- M: [M, c, b, a, …]
  (.let_ "M" (.ite (v# 0) (v# 1) (v# 2))
  -- m: [m, M, c, b, a, …]
  (.let_ "m" (.ite (v# 1) (v# 3)
    (v# 2))
  -- the lines: [L0, m, M, …] up to [L3, L2, L1, L0, m, M, …], each through `opq64`: Clang's SLP
  -- vectorizer packs the four into vectors and doubles the latency
  (.note (.rem "\nsqrt(x^2 + y^2) / 2 is approximated by the largest of four lines in M and m.") <|
    .let_ "L0" (.opq64 <| lineIR wHA0 wHB0 (v# 1) (v# 0))
  (.let_ "L1" (.opq64 <| lineIR wHA1 wHB1 (v# 2) (v# 1))
  (.let_ "L2" (.opq64 <| lineIR wHA2 wHB2 (v# 3)
    (v# 2))
  (.let_ "L3" (.opq64 <| lineIR wHA3 wHB3 (v# 4)
    (v# 3))
  -- [q01, L3, L2, L1, L0, …], then [q23, q01, …], then [k, q23, q01, …]
  (.let_ "q01" (maxIR (v# 3) (v# 2))
  (.let_ "q23" (maxIR (v# 2) (v# 1))
  (.let_ "k" (maxIR (v# 1) (v# 0))
    (.note (.rem "Double the halved value.") <|
     .add64 (v# 0) (v# 0)))))))))))))

set_option maxRecDepth 8000 in
private theorem kerIR_eval (x y : Binary64) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = k4K x y := by
  unfold kerIR maxIR lineIR k4K
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

/-- The program. -/
def fn : Fn2D := ⟨"mathri_hypot_p45", hShellIR kerIR⟩

private theorem fn_run : fn.run = hypotP45 := by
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
