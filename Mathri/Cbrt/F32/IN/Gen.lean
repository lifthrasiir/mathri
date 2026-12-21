/-
`mathri_cbrtf_in` (docs/cbrtf.md), the strict enclosure of `∛x` in every rounding mode, with no
axiom (`Mathri.Cbrt.F32.inFn_spec`): the kernel of `mathri_cbrtf_cr` with the ends of its binary64
in place of the last rounding. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Cbrt.F32.IN.Spec
public import Mathri.Promise.AnyModeIn
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.IN.Gen

/-- `mathri_cbrtf_in`. -/
def fn : Mathri.IR.Fn1I := Mathri.Cbrt.F32.inFn

/-- **`mathri_cbrtf_in` keeps its promise in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : CbrtSpec32In (fn.runM m) := Mathri.Cbrt.F32.inFn_spec m

/-- The enclosure. -/
def certified : CertifiedCbrtfIn where
  fn := fn
  theorem_ := "Mathri.Cbrt.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_cbrtf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := cbrtfIn
  onRun f := CbrtSpec32In f
  promise_iff f := by
    show CbrtSpec32In f.run ↔ CbrtSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Cbrt.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Cbrt.F32.IN.Gen.spec"

end Mathri.Cbrt.F32.IN.Gen
