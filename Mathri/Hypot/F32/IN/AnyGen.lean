/-
`mathri_hypotf_in`, the enclosure of the binary32 `hypot` with no axiom, in every rounding mode
(`Mathri.Hypot.F32.hypotfInA_spec`): the kernel of `Mathri.Hypot.F32.IN.AnyKer` inside the
interval shell of `Mathri.Hypot.F32.Fn`. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Hypot.F32.IN.AnySpec
public import Mathri.Promise.AnyModeIn
public import Mathri.Hypot.Promise

@[expose] public section

namespace Mathri.Hypot.F32.IN.AnyGen

open Mathri.IR Mathri.Hypot.F32 Mathri.F64 FloatLib.Floats

/-- The kernel in the context `[wy, wx, y, x]`: `ik(ext |x|, ext |y|)`. -/
def kerIR : Exp KCtx (.tup [.f32, .f32]) :=
  ikCallA (.ext (.abs (v# 3))) (.ext (.abs (v# 2)))

private theorem kerIR_evalM (m : Mode) (x y : Binary32) :
    kerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = inKerA m x y := by
  simp only [kerIR, ikCallA_evalM]
  rfl

/-- The program. -/
def fn : Fn2I := ⟨"mathri_hypotf_in", hShellIRI kerIR⟩

private theorem fn_runM (m : Mode) : fn.runM m = hypotfInA m := by
  funext x y
  rw [Fn2I.runM, show fn.body = hShellIRI kerIR from rfl, hShellIRI_runM m (kerIR_evalM m) x y]
  rfl

/-- **`mathri_hypotf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : HypotSpec32In (fn.runM m) := by rw [fn_runM]; exact hypotfInA_spec m

/-- The enclosure. -/
def certified : CertifiedHypotfIn where
  fn := fn
  theorem_ := "Mathri.Hypot.F32.IN.AnyGen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_hypotf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := hypotfIn
  onRun f := HypotSpec32In f
  promise_iff f := by
    show HypotSpec32In f.run ↔ HypotSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Hypot.F32.IN.AnyGen.certified"
  anyMode := spec
  theorem_ := "Mathri.Hypot.F32.IN.AnyGen.spec"

end Mathri.Hypot.F32.IN.AnyGen
