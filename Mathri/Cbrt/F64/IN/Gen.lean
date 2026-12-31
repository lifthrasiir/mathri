/-
`mathri_cbrt_in` (docs/cbrt.md), with no axiom, in every rounding mode. The RN neighbor test
and the directed rounding test use the degree-six kernel. On a miss use the end words of the
integer program's grid cell (`cbInFn`).
-/
module

public import Mathri.Cbrt.F64.IN.FastMode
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

/-- `mathri_cbrt_in`: the RN and directed kernels with a common integer fallback. -/
def fn : Fn1DI :=
  InDir.choose (d6InFn cbInFn "cbrt_in_slow" "mathri_cbrt_in")
    (InDir.dFn cbInFn "cbrt_in_slow" "mathri_cbrt_in")

/-- **`mathri_cbrt_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : CbrtSpec64In (fn.runM m) :=
  InDir.choose_spec m (d6InFn_spec (cbInFn.runM_nearest ▸ specInt .nearest) _ _) (fun hm => by
    rw [funext (InDir.dFn_runM m cbInFn "cbrt_in_slow" "mathri_cbrt_in")]
    exact InDir.result_spec (specInt m) m hm true)

/-- `mathri_cbrt_in`. -/
def cbrt_in : CertifiedCbrtIn where
  fn := fn
  theorem_ := "Mathri.Cbrt.F64.IN.Gen.cbrt_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_cbrt_in` without FMA, likewise. -/
def fnNoFma : Fn1DI :=
  InDir.choose (n6InFn cbInFn "cbrt_in_slow" "mathri_cbrt_in")
    (InDir.nFn cbInFn "cbrt_in_slow" "mathri_cbrt_in")

/-- **The FMA-free `mathri_cbrt_in` keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mode) : CbrtSpec64In (fnNoFma.runM m) :=
  InDir.choose_spec m (n6InFn_spec (cbInFn.runM_nearest ▸ specInt .nearest) _ _) (fun hm => by
    rw [funext (InDir.nFn_runM m cbInFn "cbrt_in_slow" "mathri_cbrt_in")]
    exact InDir.result_spec (specInt m) m hm false)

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
