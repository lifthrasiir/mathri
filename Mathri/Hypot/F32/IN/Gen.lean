/-
`mathri_hypotf_in`, the enclosure of the binary32 `hypot` with no axiom
(`Mathri.Hypot.F32.hypotfIn_spec`): the kernel of `Mathri.Hypot.F32.IN.Kernel` inside the interval
shell of `Mathri.Hypot.F32.Fn`.
-/
module

public import Mathri.Hypot.F32.IN.Spec

@[expose] public section

namespace Mathri.Hypot.F32.IN.Gen

open Mathri.IR Mathri.Hypot.F32 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`: `ik(ext |x|, ext |y|)`. -/
def kerIR : Exp KCtx (.tup [.f32, .f32]) :=
  ikCall (.ext (.abs (v# 3))) (.ext (.abs (v# 2)))

private theorem kerIR_eval (x y : Binary32) :
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = inKer x y := by
  simp only [kerIR, ikCall_eval]
  rfl

/-- The program. -/
def fn : Fn2I := ⟨"mathri_hypotf_in", hShellIRI kerIR⟩

private theorem fn_run : fn.run = hypotfIn := by
  funext x y
  rw [Fn2I.run, show fn.body = hShellIRI kerIR from rfl, hShellIRI_run kerIR_eval x y]
  rfl

theorem fn_spec : HypotSpec32In fn.run := by rw [fn_run]; exact hypotfIn_spec

/-- The enclosure. -/
def certified : CertifiedHypotfIn where
  fn := fn
  theorem_ := "Mathri.Hypot.F32.hypotfIn_spec"
  sound := fn_spec

end Mathri.Hypot.F32.IN.Gen
