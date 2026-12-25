/-
`mathri_hypotf_in`, the enclosure of the binary32 `hypot` with no axiom, in every rounding mode
(`Mathri.Hypot.F32.hypotfInA_spec`): the kernel of `Mathri.Hypot.F32.IN.AnyKer` inside the
interval shell of `Mathri.Hypot.F32.Fn`. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Hypot.F32.IN.AnySpec
public import Mathri.Hypot.F32.IN.Quick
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

/-- The program for every mode, with the exact residual. -/
def slowFn : Fn2I := ⟨"mathri_hypotf_in", hShellIRI kerIR⟩

private theorem slowFn_runM (m : Mode) : slowFn.runM m = hypotfInA m := by
  funext x y
  rw [Fn2I.runM, show slowFn.body = hShellIRI kerIR from rfl, hShellIRI_runM m (kerIR_evalM m) x y]
  rfl

theorem slowSpec (m : Mode) : HypotSpec32In (slowFn.runM m) := by
  rw [slowFn_runM]; exact hypotfInA_spec m

/-- The program: the fast path in round-to-nearest, the other program in the other modes. -/
def fn : Fn2I :=
  Fn2I.dualRn "mathri_hypotf_in" "hypotf_in_dir" (hfInFn slowFn "hypotf_in_slow" "mathri_hypotf_in")
    slowFn

/-- **`mathri_hypotf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : HypotSpec32In (fn.runM m) :=
  Fn2I.dualRn_spec _ _ m _ (hfInFn_spec (slowFn.runM_nearest ▸ slowSpec .nearest) _ _) slowSpec

/-- The enclosure. -/
def certified : CertifiedHypotfIn where
  fn := fn
  theorem_ := "Mathri.Hypot.F32.IN.AnyGen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The program without FMA: the exact residual in every mode. The fast path uses no FMA either, but its
steps on words lose there: GCC splits every comparison of a 256-bit integer vector into scalars on an x86
with AVX and no AVX2. -/
def certifiedNoFma : CertifiedHypotfIn where
  fn := slowFn
  theorem_ := "Mathri.Hypot.F32.IN.AnyGen.certifiedNoFma"
  sound := slowFn.runM_nearest ▸ slowSpec .nearest

/-- `mathri_hypotf_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := hypotfIn
  onRun f := HypotSpec32In f
  promise_iff f := by
    show HypotSpec32In f.run ↔ HypotSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := slowFn
  implThm := "Mathri.Hypot.F32.IN.AnyGen.certifiedNoFma"
  anyMode := slowSpec
  theorem_ := "Mathri.Hypot.F32.IN.AnyGen.slowSpec"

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
