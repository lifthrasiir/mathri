/-
`mathri_cosf_in`, the strict enclosure of `cos x` in every rounding mode (`spec`): in
round-to-nearest-even the earlier program of `Mathri.Cos.F32.IN.Gen` (under
`Mathri.TMD.cosf_in_tmd`), which is faster there; in the other modes the CellPoly kernel of
`mathri_cosf_cr` (`Mathri.Cos.F32.CR.CellPoly.Gen`) inside the interval shell of
`Mathri.Sin.F32.IN.CellFn` (under `Mathri.TMD.cosf_cell`; `Mathri.Sin.scpInCosFn_spec`), on the
test of the mode `Mathri.F32.dualInFn`. The C tests the mode once, as a scalar, and runs one of
the two whole programs, each with its own constants (`Mathri.Emit.bodyLines`); the ends of the
kernel come from one comparison and two selects (`Mathri.F32.cpTail2IR`).
-/
module

public import Mathri.Sin.F32.IN.CellSpec
public import Mathri.Cos.F32.IN.Gen
public import Mathri.Cos.F32.CR.CellPoly.Gen
public import Mathri.F32.DualIn
public import Mathri.Promise.AnyModeIn
public import Mathri.Cos.Promise

@[expose] public section

namespace Mathri.Cos.F32.IN.Inst

open Mathri.Sin Mathri.Cos.F32.CR.CellPoly.Gen Mathri.Cos.F32.CR.CellPoly.Data

/-- The CellPoly program. -/
def cellFn : Mathri.IR.Fn1I := scpInFn true W E H "mathri_cosf_in"

theorem cellFnSpec (m : Mathri.IR.Mode) : Mathri.Cos.CosSpec32In (cellFn.runM m) :=
  scpInCosFn_spec ok Mathri.Cos.F32.CR.CellPoly.Gen.cell _ m

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_cosf_in" Mathri.Cos.F32.IN.Gen.certified.fn cellFn

theorem spec (m : Mathri.IR.Mode) : Mathri.Cos.CosSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ Mathri.Cos.F32.IN.Gen.certified.sound (fun m _ => cellFnSpec m) m

/-- The enclosure of `cos x`. -/
def cosf_in : Mathri.Cos.CertifiedCosfIn where
  fn := fn
  theorem_ := "Mathri.Cos.F32.IN.Inst.cosf_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_cosf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := Mathri.Cos.cosfIn
  onRun f := Mathri.Cos.CosSpec32In f
  promise_iff f := by
    show Mathri.Cos.CosSpec32In f.run ↔ Mathri.Cos.CosSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Cos.F32.IN.Inst.cosf_in"
  anyMode := spec
  theorem_ := "Mathri.Cos.F32.IN.Inst.spec"

end Mathri.Cos.F32.IN.Inst
