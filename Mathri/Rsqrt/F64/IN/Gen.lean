/-
`mathri_rsqrt_in` (docs/rsqrt.md), with no axiom, in every rounding mode (`spec`). With FMA, a fast path in
round-to-nearest (`Mathri.Rsqrt.F64.fastInFn`) and one for the other modes (`Mathri.Rsqrt.F64.wideInFn`); without
(`rsqrt_inNoFma`) the one of round-to-nearest is the kernel of the FMA-free `mathri_rsqrt_cr` and the neighbour test
(`Mathri.Rsqrt.F64.fastInNFn`). Where that fails, and without FMA in the other modes, the integer program
(`Mathri.Rsqrt.F64.rsInFn`): the grid point of `mathri_rsqrt_cr_int` (`Mathri.Rsqrt.F64.rsPt`) and the end words of its
cell (`Mathri.F64.cellPtIn`).
-/
module

public import Mathri.Rsqrt.F64.IN.Near
public import Mathri.Rsqrt.F64.IN.Wide
public import Mathri.Promise.DualIn
public import Mathri.Rsqrt.F64.IN.NoFma.Quick
public import Mathri.Rsqrt.F64.IN.Spec
public import Mathri.Rsqrt.Promise
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Rsqrt.F64.IN.Gen

open Mathri.IR Mathri.Rsqrt.F64

/-- **The integer program keeps the promise in every rounding mode.** -/
theorem specInt (m : Mode) : RsqrtSpec64In (rsInFn.runM m) := by
  rw [show rsInFn.runM m = rsInF m from funext (rsInFn_runM m)]
  exact rsInF_spec m

/-- What the directed modes run: the fast path for them, and where it cannot decide the integer program. -/
def dir : Fn1DI := wideInFn rsInFn "rsqrt_in_slow" "mathri_rsqrt_in_wide"

/-- `mathri_rsqrt_in`: a fast path in round-to-nearest, `dir` in the other modes. -/
def fn : Fn1DI :=
  Fn1DI.dualRn "mathri_rsqrt_in" "rsqrt_in_wide" (fastInFn rsInFn "rsqrt_in_slow" "mathri_rsqrt_in") dir

/-- **`mathri_rsqrt_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : RsqrtSpec64In (fn.runM m) :=
  Fn1DI.dualRn_spec _ _ m _ (fastInFn_spec (rsInFn.runM_nearest ▸ specInt .nearest) _ _)
    fun m => wideInFn_spec m (specInt m) _ _

/-- The FMA-free `mathri_rsqrt_in`: a fast path in round-to-nearest, the integer program in the other modes. -/
def fnNoFma : Fn1DI :=
  Fn1DI.dualRn "mathri_rsqrt_in" "rsqrt_in_dir" (fastInNFn rsInFn "rsqrt_in_slow" "mathri_rsqrt_in")
    rsInFn

/-- **The FMA-free `mathri_rsqrt_in` keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mode) : RsqrtSpec64In (fnNoFma.runM m) :=
  Fn1DI.dualRn_spec _ _ m _ (fastInNFn_spec (rsInFn.runM_nearest ▸ specInt .nearest) _ _) specInt

/-- `mathri_rsqrt_in`. -/
def rsqrt_in : CertifiedRsqrtIn where
  fn := fn
  theorem_ := "Mathri.Rsqrt.F64.IN.Gen.rsqrt_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_rsqrt_in` without FMA. -/
def rsqrt_inNoFma : CertifiedRsqrtIn where
  fn := fnNoFma
  theorem_ := "Mathri.Rsqrt.F64.IN.Gen.rsqrt_inNoFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_rsqrt_in` in every rounding mode. -/
def any : AnyModeIn where
  F := rsqrtIn
  onRun f := RsqrtSpec64In f
  promise_iff f := by
    show RsqrtSpec64In f.run ↔ RsqrtSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Rsqrt.F64.IN.Gen.rsqrt_in"
  anyMode := spec
  theorem_ := "Mathri.Rsqrt.F64.IN.Gen.spec"

/-- The FMA-free `mathri_rsqrt_in` in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := rsqrtIn
  onRun f := RsqrtSpec64In f
  promise_iff f := by
    show RsqrtSpec64In f.run ↔ RsqrtSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Rsqrt.F64.IN.Gen.rsqrt_inNoFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Rsqrt.F64.IN.Gen.specNoFma"

end Mathri.Rsqrt.F64.IN.Gen
