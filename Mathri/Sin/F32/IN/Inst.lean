/-
`mathri_sinf_in`, the strict enclosure of `sin x` in every rounding mode (`spec`): in
round-to-nearest-even the earlier program of `Mathri.Sin.F32.IN.Gen` (under
`Mathri.TMD.sinf_in_tmd`), which is faster there; in the other modes the CellPoly kernel of
`mathri_sinf_cr` (`Mathri.Sin.F32.CR.CellPoly.Gen`) inside the interval shell of
`Mathri.Sin.F32.IN.CellFn` (under `Mathri.TMD.sinf_cell`; `Mathri.Sin.scpInSinFn_spec`), on the
test of the mode `Mathri.F32.dualInFn`. The C tests the mode once, as a scalar, and runs one of
the two whole programs, each with its own constants (`Mathri.Emit.bodyLines`); the ends of the
kernel come from one comparison and two selects (`Mathri.F32.cpTail2IR`).
-/
module

public import Mathri.Sin.F32.IN.CellSpec
public import Mathri.Sin.F32.IN.Gen
public import Mathri.Sin.F32.CR.CellPoly.Gen
public import Mathri.F32.DualIn
public import Mathri.Promise.AnyModeIn
public import Mathri.Sin.Promise

@[expose] public section

namespace Mathri.Sin.F32.IN.Inst

open Mathri.Sin Mathri.Sin.F32.CR.CellPoly.Gen Mathri.Sin.F32.CR.CellPoly.Data

/-- The CellPoly program. -/
def cellFn : Mathri.IR.Fn1I := scpInFn false W E H "mathri_sinf_in"

theorem cellFnSpec (m : Mathri.IR.Mode) : SinSpec32In (cellFn.runM m) :=
  scpInSinFn_spec ok Mathri.Sin.F32.CR.CellPoly.Gen.cell _ m

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_sinf_in" Mathri.Sin.F32.IN.Gen.certified.fn cellFn

theorem spec (m : Mathri.IR.Mode) : SinSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ Mathri.Sin.F32.IN.Gen.certified.sound (fun m _ => cellFnSpec m) m

/-- The enclosure of `sin x`. -/
def sinf_in : CertifiedSinfIn where
  fn := fn
  theorem_ := "Mathri.Sin.F32.IN.Inst.sinf_in"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_sinf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := sinfIn
  onRun f := SinSpec32In f
  promise_iff f := by
    show SinSpec32In f.run ↔ SinSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Sin.F32.IN.Inst.sinf_in"
  anyMode := spec
  theorem_ := "Mathri.Sin.F32.IN.Inst.spec"

end Mathri.Sin.F32.IN.Inst
