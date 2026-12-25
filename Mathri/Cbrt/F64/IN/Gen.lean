/-
`mathri_cbrt_in` (docs/cbrt.md), with no axiom, in every rounding mode (`spec`). In round-to-nearest, the
kernel of `mathri_cbrt_cr` and the neighbour test, with FMA (`Mathri.Cbrt.F64.d6InFn`) and without
(`cbrt_inNoFma`, `Mathri.Cbrt.F64.n6InFn`); where that fails and in the other modes, the integer program
(`Mathri.Cbrt.F64.cbInFn`): the grid point of `mathri_cbrt_cr_int` (`Mathri.Cbrt.F64.cbPt`) and the end
words of its cell (`Mathri.F64.cellPtIn`).
-/
module

public import Mathri.Cbrt.F64.IN.Quick
public import Mathri.Cbrt.F64.IN.QuickNoFma
public import Mathri.Cbrt.F64.IN.Spec
public import Mathri.Cbrt.Promise
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Cbrt.F64.IN.Gen

open Mathri.IR Mathri.Cbrt.F64

/-- **The integer program keeps the promise in every rounding mode.** -/
theorem specInt (m : Mode) : CbrtSpec64In (cbInFn.runM m) := by
  rw [show cbInFn.runM m = cbInF m from funext (cbInFn_runM m)]
  exact cbInF_spec m

/-- `mathri_cbrt_in`: the fast path in round-to-nearest, the integer program in the other modes. -/
def fn : Fn1DI :=
  Fn1DI.dualRn "mathri_cbrt_in" "cbrt_in_dir" (d6InFn cbInFn "cbrt_in_slow" "mathri_cbrt_in")
    cbInFn

/-- **`mathri_cbrt_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : CbrtSpec64In (fn.runM m) :=
  Fn1DI.dualRn_spec _ _ m _ (d6InFn_spec (cbInFn.runM_nearest ▸ specInt .nearest) _ _) specInt

/-- `mathri_cbrt_in`. -/
def cbrt_in : CertifiedCbrtIn where
  fn := fn
  theorem_ := "Mathri.Cbrt.F64.IN.Gen.cbrt_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_cbrt_in` without FMA, likewise. -/
def fnNoFma : Fn1DI :=
  Fn1DI.dualRn "mathri_cbrt_in" "cbrt_in_dir" (n6InFn cbInFn "cbrt_in_slow" "mathri_cbrt_in")
    cbInFn

/-- **The FMA-free `mathri_cbrt_in` keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mode) : CbrtSpec64In (fnNoFma.runM m) :=
  Fn1DI.dualRn_spec _ _ m _ (n6InFn_spec (cbInFn.runM_nearest ▸ specInt .nearest) _ _) specInt

/-- `mathri_cbrt_in` without FMA. -/
def cbrt_inNoFma : CertifiedCbrtIn where
  fn := fnNoFma
  theorem_ := "Mathri.Cbrt.F64.IN.Gen.cbrt_inNoFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_cbrt_in` in every rounding mode. -/
def any : AnyModeIn where
  F := cbrtIn
  onRun f := CbrtSpec64In f
  promise_iff f := by
    show CbrtSpec64In f.run ↔ CbrtSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Cbrt.F64.IN.Gen.cbrt_in"
  anyMode := spec
  theorem_ := "Mathri.Cbrt.F64.IN.Gen.spec"

/-- The FMA-free `mathri_cbrt_in` in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := cbrtIn
  onRun f := CbrtSpec64In f
  promise_iff f := by
    show CbrtSpec64In f.run ↔ CbrtSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Cbrt.F64.IN.Gen.cbrt_inNoFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Cbrt.F64.IN.Gen.specNoFma"

end Mathri.Cbrt.F64.IN.Gen
