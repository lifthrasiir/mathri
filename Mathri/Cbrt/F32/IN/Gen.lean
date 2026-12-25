/-
`mathri_cbrtf_in` (docs/cbrtf.md), the strict enclosure of `∛x` in every rounding mode, with no axiom
(`spec`). With FMA and in round-to-nearest, the kernel of `mathri_cbrtf_cr` and the neighbour test
(`Mathri.Cbrt.F32.d3InFn`); where that fails, in the other modes and without FMA (`noFma`), the kernel of
`mathri_cbrtf_cr_d5` with the ends of its binary64 in place of the last rounding (`Mathri.Cbrt.F32.inFn`).
The C runs both without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Cbrt.F32.IN.Quick
public import Mathri.Cbrt.F32.IN.Spec
public import Mathri.Promise.AnyModeIn
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.IN.Gen

/-- `mathri_cbrtf_in`: the fast path in round-to-nearest, the other program in the other modes. -/
def fn : Mathri.IR.Fn1I :=
  Mathri.IR.Fn1I.dualRn "mathri_cbrtf_in" "cbrtf_in_dir"
    (d3InFn inFn "cbrtf_in_slow" "mathri_cbrtf_in") inFn

/-- **`mathri_cbrtf_in` keeps its promise in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : CbrtSpec32In (fn.runM m) :=
  Mathri.IR.Fn1I.dualRn_spec _ _ m _ (d3InFn_spec (inFn.runM_nearest ▸ inFn_spec .nearest) _ _)
    inFn_spec

/-- **The FMA-free `mathri_cbrtf_in` keeps its promise in every rounding mode**, with no axiom. -/
theorem specNoFma (m : Mathri.IR.Mode) : CbrtSpec32In (inFn.runM m) := inFn_spec m

/-- The enclosure without FMA. -/
def noFma : CertifiedCbrtfIn where
  fn := inFn
  theorem_ := "Mathri.Cbrt.F32.IN.Gen.noFma"
  sound := inFn.runM_nearest ▸ specNoFma .nearest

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

/-- The FMA-free `mathri_cbrtf_in` in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := cbrtfIn
  onRun f := CbrtSpec32In f
  promise_iff f := by
    show CbrtSpec32In f.run ↔ CbrtSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Cbrt.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Cbrt.F32.IN.Gen.specNoFma"

end Mathri.Cbrt.F32.IN.Gen
