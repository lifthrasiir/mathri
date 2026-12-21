/-
`mathri_rsqrt_in`: the grid point of `mathri_rsqrt_cr` (`Mathri.Rsqrt.F64.rsPt`) and the end words
of its cell (`Mathri.F64.cellPtIn`) in place of the last rounded addition. No axiom, and the
promise holds in every rounding mode (`spec`). No FMA: one program.
-/
module

public import Mathri.Rsqrt.F64.IN.Spec
public import Mathri.Rsqrt.Promise
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Rsqrt.F64.IN.Gen

open Mathri.IR Mathri.Rsqrt.F64

/-- **`mathri_rsqrt_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : RsqrtSpec64In (rsInFn.runM m) := by
  rw [show rsInFn.runM m = rsInF m from funext (rsInFn_runM m)]
  exact rsInF_spec m

/-- `mathri_rsqrt_in`. -/
def rsqrt_in : CertifiedRsqrtIn where
  fn := rsInFn
  theorem_ := "Mathri.Rsqrt.F64.IN.Gen.rsqrt_in"
  sound := rsInFn.runM_nearest ▸ spec .nearest

/-- `mathri_rsqrt_in` in every rounding mode. -/
def any : AnyModeIn where
  F := rsqrtIn
  onRun f := RsqrtSpec64In f
  promise_iff f := by
    show RsqrtSpec64In f.run ↔ RsqrtSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := rsInFn
  implThm := "Mathri.Rsqrt.F64.IN.Gen.rsqrt_in"
  anyMode := spec
  theorem_ := "Mathri.Rsqrt.F64.IN.Gen.spec"

end Mathri.Rsqrt.F64.IN.Gen
