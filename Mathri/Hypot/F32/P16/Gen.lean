/-
`mathri_hypotf_p16`, the binary32 `hypot` within `2^16` ulp (`Mathri.Hypot.F32.hypotfP16_spec`):
the largest of four lines `αₖ·max(|x|, |y|) + βₖ·min(|x|, |y|)` in binary64
(`Mathri.Hypot.F32.k4K`) inside the shell of `Mathri.Hypot.F32.Fn`.
-/
import Mathri.Hypot.F32.P16.Spec

namespace Mathri.Hypot.F32.P16.Gen

open Mathri.IR Mathri.Hypot.F32 Mathri.F64 FloatLib.Floats

/-- A line of the coefficient words `wa`, `wb` at `(M, m)`. -/
def lineIR {Γ : List Ty} (wa wb : Nat) (M m : Exp Γ .f64) : Exp Γ .f64 :=
  .add64 (.mul64 (.f64 wa) M) (.mul64 (.f64 wb) m)

/-- The larger of two values. -/
def maxIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 := .ite (.lt64 a b) b a

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR : Exp KCtx .f32 :=
  -- a: [a, wy, wx, y, x]
  .let_ (.abs (.var (.succ (.succ (.succ .zero)))))
  -- b: [b, a, …]
  (.let_ (.abs (.var (.succ (.succ (.succ .zero)))))
  -- c: [c, b, a, …]
  (.let_ (.lt (.var (.succ .zero)) (.var .zero))
  -- M: [M, c, b, a, …]
  (.let_ (.ext (.ite (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero)))))
  -- m: [m, M, c, b, a, …]
  (.let_ (.ext (.ite (.var (.succ .zero)) (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero)))))
  -- the lines: [L0, m, M, …] up to [L3, L2, L1, L0, m, M, …]
  (.let_ (lineIR wA0 wB0 (.var (.succ .zero)) (.var .zero))
  (.let_ (lineIR wA1 wB1 (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  (.let_ (lineIR wA2 wB2 (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero))))
  (.let_ (lineIR wA3 wB3 (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var (.succ (.succ (.succ .zero)))))
  -- [q01, L3, L2, L1, L0, …], then [q23, q01, …]
  (.let_ (maxIR (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero))))
  (.let_ (maxIR (.var (.succ (.succ .zero))) (.var (.succ .zero)))
    (.rnd (maxIR (.var (.succ .zero)) (.var .zero)))))))))))))

set_option maxRecDepth 8000 in
theorem kerIR_eval (x y : Binary32) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = rndF (k4K x y) := by
  rfl

/-- The program. -/
def fn : Fn2 := ⟨"mathri_hypotf_p16", hShellIR kerIR⟩

theorem fn_run : fn.run = hypotfP16 := by
  funext x y
  rw [Fn2.run, show fn.body = hShellIR kerIR from rfl]
  exact hShellIR_run kerIR_eval x y

theorem fn_spec : HypotSpec32 fn.run 16 := by rw [fn_run]; exact hypotfP16_spec

/-- Within `2^16` ulp. -/
def certified : CertifiedHypotf where
  fn := fn
  p := 16
  theorem_ := "Mathri.Hypot.F32.hypotfP16_spec"
  sound := fn_spec

end Mathri.Hypot.F32.P16.Gen
