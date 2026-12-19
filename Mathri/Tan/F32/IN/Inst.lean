/-
`mathri_tanf_in`, the strict enclosure of `tan x` in every rounding mode (`spec`): in
round-to-nearest-even the earlier program of `Mathri.Tan.F32.IN.Gen` (under
`Mathri.TMD.tanf_in_tmd`), which is faster there; in the other modes the CellPoly kernel of
`mathri_tanf_cr` (`Mathri.Tan.F32.CR.CellPoly.Gen`) inside the interval shell of
`Mathri.Tan.F32.IN.CellFn` (under `Mathri.TMD.tanf_cell`; `Mathri.Tan.tcpInFn_spec`), on the test
of the mode `Mathri.F32.dualInFn`. The C tests the mode once, as a scalar, and runs one of the two
whole programs; the ends of the kernel come from one comparison and two selects
(`Mathri.F32.tail2IR`).
-/
module

public import Mathri.Tan.F32.IN.CellSpec
public import Mathri.Tan.F32.IN.Gen
public import Mathri.Tan.F32.CR.CellPoly.Gen
public import Mathri.F32.DualIn
public import Mathri.Promise.AnyModeIn
public import Mathri.Tan.Promise

@[expose] public section

namespace Mathri.Tan.F32.IN.Inst

open Mathri.Tan Mathri.Tan.F32.CR.CellPoly.Gen Mathri.Tan.F32.CR.CellPoly.Data
  Mathri.Tan.F32.CR.CellPoly.HashData

/-- The CellPoly program. -/
def cellFn : Mathri.IR.Fn1I := tcpInFn W E H "mathri_tanf_in"

theorem cellFnSpec (m : Mathri.IR.Mode) : TanSpec32In (cellFn.runM m) :=
  tcpInFn_spec ok Mathri.Tan.F32.CR.CellPoly.Gen.cell _ m

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_tanf_in" Mathri.Tan.F32.IN.Gen.certified.fn cellFn

theorem spec (m : Mathri.IR.Mode) : TanSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ Mathri.Tan.F32.IN.Gen.certified.sound (fun m _ => cellFnSpec m) m

/-- The enclosure of `tan x`. -/
def tanf_in : CertifiedTanfIn where
  fn := fn
  theorem_ := "Mathri.Tan.F32.IN.Inst.tanf_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_tanf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := tanfIn
  onRun f := TanSpec32In f
  promise_iff f := by
    show TanSpec32In f.run ↔ TanSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Tan.F32.IN.Inst.tanf_in"
  anyMode := spec
  theorem_ := "Mathri.Tan.F32.IN.Inst.spec"

end Mathri.Tan.F32.IN.Inst
