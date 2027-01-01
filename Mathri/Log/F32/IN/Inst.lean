/-
The program of `mathri_logf_in` without a fast path (without FMA the whole program), the strict enclosure of `log x` in every rounding mode under the axiom of
`mathri_logf_cr`, `Mathri.TMD.logf_cell` (`Mathri.Log.lInCPFn_spec`): the kernel of
`mathri_logf_cr` (`Mathri.Log.F32.CR.CellPoly.Gen`) inside the interval shell
`Mathri.Log2.l2InMIR`, with the exceptions of `mathri_logf_cr` and the inputs it evaluates in each
mode listed with a binary64 strictly inside the cell of `log x`. The C runs it without the
rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Log.F32.IN.CellSpec
public import Mathri.Log.F32.CR.CellPoly.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Log.Promise

@[expose] public section

namespace Mathri.Log.F32.IN.Inst

open Mathri.Log Mathri.Log2 Mathri.CellPoly

/-- The exceptions of `mathri_logf_cr`, then the inputs it evaluates, with binary64 values inside
their cells. -/
def E : List (ℕ × ℕ) := Mathri.Log.F32.CR.CellPoly.Gen.E ++ Mathri.Log.F32.CR.CellPoly.Gen.hard

/-- The perfect hash of the listed words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x8f5e0a61#32, 7⟩

set_option maxRecDepth 100000 in
theorem hashOK : E = [] ∨ cpHashOK H E = true := Or.inr (by decide +kernel)

theorem excOK : lcpExcOK E Mathri.TMD.logfCellNear = true := by
  have h1 := Mathri.Log.F32.CR.CellPoly.Gen.excOK
  have h2 := Mathri.Log.F32.CR.CellPoly.Gen.hardCell
  unfold lcpExcOK at h1 h2 ⊢
  rw [E, List.all_append, h1, h2, Bool.and_self]

set_option maxRecDepth 100000 in
theorem cover : (Mathri.Log.F32.CR.CellPoly.Gen.hard.map Prod.fst ++
    Mathri.Log.F32.CR.CellPoly.Gen.E.map Prod.fst).all (fun w => (E.map Prod.fst).contains w) =
      true := by
  decide +kernel

/-- `mathri_logf_in` without FMA, and the slow path with (`Mathri.Log.F32.IN.Gen`). -/
def fn : Mathri.IR.Fn1I :=
  lInCPFn2 Mathri.Log.F32.CR.CellPoly.Gen.W Mathri.Log.F32.CR.CellPoly.Gen.C E H "mathri_logf_in"

/-- **`mathri_logf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : LogSpec32In (fn.runM m) :=
  lInCPFn_spec Mathri.Log.F32.CR.CellPoly.Gen.ok Mathri.TMD.logf_cell excOK cover hashOK _ m

/-- The enclosure without FMA. -/
def inNoFma : CertifiedLogfIn where
  fn := fn
  theorem_ := "Mathri.Log.F32.IN.Inst.inNoFma"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_logf_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := logfIn
  onRun f := LogSpec32In f
  promise_iff f := by
    show LogSpec32In f.run ↔ LogSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log.F32.IN.Inst.inNoFma"
  anyMode := spec
  theorem_ := "Mathri.Log.F32.IN.Inst.spec"

end Mathri.Log.F32.IN.Inst
