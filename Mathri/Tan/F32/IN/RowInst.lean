/-
`mathri_tanf_in` with the row kernel of `mathri_tanf_cr` and the neighbour test in round-to-nearest-even
(`Mathri.Tan.F32.IN.Quick`), the program of `Mathri.Tan.F32.IN.Gen` where these do not serve, and the
CellPoly program in the other modes, as `Mathri.Tan.F32.IN.Inst`.

It is faster than `Inst` in scalar code, but a row is eight gathers per lane, so its x8 and x16 versions are
slower. It stays unregistered until an `in` can have an SPMD program of its own (docs/optimizing.md).
-/
module

public import Mathri.Tan.F32.IN.Inst
public import Mathri.Tan.F32.IN.Quick

@[expose] public section

namespace Mathri.Tan.F32.IN.RowInst

open Mathri.Tan
open Mathri.Tan.F32.IN.Inst (cellFn cellFnSpec)

/-- The row kernel with the neighbour test in round-to-nearest-even; the earlier program where it
does not serve. -/
def rowFn : Mathri.IR.Fn1I :=
  ⟨"mathri_tanf_in", Tan.Row.tnInIR Mathri.Tan.F32.IN.Gen.certified.fn "tanf_in_slow"⟩

theorem rowFnSpec : TanSpec32In rowFn.run := by
  have e : rowFn.run = Tan.Row.tnInFn Mathri.Tan.F32.IN.Gen.certified.fn.run :=
    funext fun x => Tan.Row.tnInIR_run _ _ _ x
  rw [e]
  exact Tan.Row.tnInFn_tan Mathri.Tan.F32.IN.Gen.certified.sound

/-- The row program in round-to-nearest-even, the CellPoly program in the other modes. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_tanf_in" rowFn cellFn

theorem spec (m : Mathri.IR.Mode) : TanSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ rowFnSpec (fun m _ => cellFnSpec m) m

/-- The enclosure of `tan x`. -/
def tanf_in : CertifiedTanfIn where
  fn := fn
  theorem_ := "Mathri.Tan.F32.IN.RowInst.tanf_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_tanf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := tanfIn
  onRun f := TanSpec32In f
  promise_iff f := by
    show TanSpec32In f.run ↔ TanSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Tan.F32.IN.RowInst.tanf_in"
  anyMode := spec
  theorem_ := "Mathri.Tan.F32.IN.RowInst.spec"

end Mathri.Tan.F32.IN.RowInst
