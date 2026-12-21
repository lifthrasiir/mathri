/-
`mathri_cbrt_in`: the grid point of `mathri_cbrt_cr` (`Mathri.Cbrt.F64.cbPt`) and the end words of
its cell (`Mathri.F64.cellPtIn`) in place of the last rounded addition. No axiom, and the
promise holds in every rounding mode (`spec`). No FMA: one program.
-/
module

public import Mathri.Cbrt.F64.IN.Spec
public import Mathri.Cbrt.Promise
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Cbrt.F64.IN.Gen

open Mathri.IR Mathri.Cbrt.F64

/-- **`mathri_cbrt_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : CbrtSpec64In (cbInFn.runM m) := by
  rw [show cbInFn.runM m = cbInF m from funext (cbInFn_runM m)]
  exact cbInF_spec m

/-- `mathri_cbrt_in`. -/
def cbrt_in : CertifiedCbrtIn where
  fn := cbInFn
  theorem_ := "Mathri.Cbrt.F64.IN.Gen.cbrt_in"
  sound := cbInFn.runM_nearest ▸ spec .nearest

/-- `mathri_cbrt_in` in every rounding mode. -/
def any : AnyModeIn where
  F := cbrtIn
  onRun f := CbrtSpec64In f
  promise_iff f := by
    show CbrtSpec64In f.run ↔ CbrtSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := cbInFn
  implThm := "Mathri.Cbrt.F64.IN.Gen.cbrt_in"
  anyMode := spec
  theorem_ := "Mathri.Cbrt.F64.IN.Gen.spec"

end Mathri.Cbrt.F64.IN.Gen
