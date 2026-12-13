/-
`mathri_hypotf_cr`, the binary32 `hypot` correctly rounded with no axiom
(`Mathri.Hypot.F32.hypotfCR_spec`): the binary64 kernel of `Mathri.Hypot.F32.CR.Kernel` inside the
shell of `Mathri.Hypot.F32.Fn`. Binary32 `x² + y²` has no hard cases a binary64 square root cannot
settle, so no table-maker's-dilemma axiom is needed.
-/
module

public import Mathri.Hypot.F32.CR.Spec

@[expose] public section

namespace Mathri.Hypot.F32.CR.Gen

open Mathri.IR Mathri.Hypot.F32 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`: `rnd(hk(ext |x|, ext |y|))`. -/
def kerIR : Exp KCtx .f32 :=
  .rnd (hkCall (.ext (.abs (v# 3)))
    (.ext (.abs (v# 2))))

private theorem kerIR_eval (x y : Binary32) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = crKer x y := by
  simp only [kerIR, Exp.evalP, hkCall_eval]
  rfl

/-- The program. -/
def fn : Fn2 := ⟨"mathri_hypotf_cr", hShellIR kerIR⟩

private theorem fn_run : fn.run = hypotfCR := by
  funext x y
  rw [Fn2.run, show fn.body = hShellIR kerIR from rfl]
  exact hShellIR_run kerIR_eval x y

theorem fn_spec : HypotSpec32CR fn.run := by rw [fn_run]; exact hypotfCR_spec

/-- Correctly rounded. -/
def certified : CertifiedHypotfCR where
  fn := fn
  theorem_ := "Mathri.Hypot.F32.hypotfCR_spec"
  sound := fn_spec

end Mathri.Hypot.F32.CR.Gen
