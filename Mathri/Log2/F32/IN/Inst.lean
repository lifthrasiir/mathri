/-
The program of `mathri_log2f_in` without a fast path (without FMA the whole program), the strict enclosure of `log2 x` in every rounding mode under the axiom of
`mathri_log2f_cr`, `Mathri.TMD.log2f_cell` (`Mathri.Log2.l2InCPFn_spec`): the kernel of
`mathri_log2f_cr` (`Mathri.Log2.F32.CR.CellPoly.Gen`) inside the interval shell
`Mathri.Log2.l2InMIR`. `mathri_log2f_cr` has no exceptions and evaluates no input, so none is
listed. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Log2.F32.IN.CellSpec
public import Mathri.Log2.F32.CR.CellPoly.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Log2.Promise

@[expose] public section

namespace Mathri.Log2.F32.IN.Inst

open Mathri.Log2 Mathri.CellPoly

/-- The listed inputs: none. -/
def E : List (ℕ × ℕ) := []

/-- No hash. -/
def H : Mathri.IR.ExHash := ⟨0x00000001#32, 1⟩

theorem hashOK : E = [] ∨ cpHashOK H E = true := Or.inl rfl

theorem excOK : lcpExcOK E Mathri.TMD.log2fCellNear = true := rfl

theorem cover : (Mathri.Log2.F32.CR.CellPoly.Gen.hard.map Prod.fst ++
    Mathri.Log2.F32.CR.CellPoly.Gen.E.map Prod.fst).all (fun w => (E.map Prod.fst).contains w) =
      true := rfl

/-- `mathri_log2f_in` without FMA, and the slow path with (`Mathri.Log2.F32.IN.Gen`). -/
def fn : Mathri.IR.Fn1I :=
  l2InCPFn Mathri.Log2.F32.CR.CellPoly.Gen.W Mathri.Log2.F32.CR.CellPoly.Gen.C E H "mathri_log2f_in"

/-- **`mathri_log2f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log2Spec32In (fn.runM m) :=
  l2InCPFn_spec Mathri.Log2.F32.CR.CellPoly.Gen.ok Mathri.TMD.log2f_cell excOK cover hashOK _ m

/-- The enclosure without FMA. -/
def inNoFma : CertifiedLog2fIn where
  fn := fn
  theorem_ := "Mathri.Log2.F32.IN.Inst.inNoFma"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log2f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := log2fIn
  onRun f := Log2Spec32In f
  promise_iff f := by
    show Log2Spec32In f.run ↔ Log2Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log2.F32.IN.Inst.inNoFma"
  anyMode := spec
  theorem_ := "Mathri.Log2.F32.IN.Inst.spec"

end Mathri.Log2.F32.IN.Inst
