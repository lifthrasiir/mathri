/-
`mathri_atanf_in`, the strict enclosure of `arctan x` in every rounding mode under the axiom of
`mathri_atanf_cr`, `Mathri.TMD.atanf_cell` (`Mathri.Atan.atInCPFn_spec`): the kernel of
`mathri_atanf_cr` (`Mathri.Atan.F32.CR.CellPoly.Gen`) with the sign of `x`, inside the interval
shell `Mathri.Atan.atInMIR`, with the exceptions of `mathri_atanf_cr` and its hard inputs (whose
negatives are exceptions, so that its rational check skips them) listed with a binary64 strictly
inside the cell. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Atan.F32.IN.CellSpec
public import Mathri.Atan.F32.CR.CellPoly.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Atan.Promise

@[expose] public section

namespace Mathri.Atan.F32.IN.Gen

open Mathri.Atan Mathri.CellPoly

/-- The exceptions of `mathri_atanf_cr`, then its hard inputs with the binary64 inside their
cells (those of their negatives, negated). -/
def E : List (ℕ × ℕ) := Mathri.Atan.F32.CR.CellPoly.Gen.E ++ [
  (0x3feefcfb, 0x3ff143ec48000000),
  (0x45cc6129, 0x3ff9215af8000000),
  (0x47b8d9fa, 0x3ff921f038000000)]

/-- The perfect hash of the listed words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x51c782d3#32, 3⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excOK : acpExcOK E Mathri.TMD.atanfCellNear = true := by decide +kernel

theorem cover : (Mathri.Atan.F32.CR.CellPoly.Gen.hard.map Prod.fst ++
    Mathri.Atan.F32.CR.CellPoly.Gen.E.map Prod.fst).all (fun w => (E.map Prod.fst).contains w) =
      true := by
  decide +kernel

/-- `mathri_atanf_in`. -/
def fn : Mathri.IR.Fn1I := atInCPFn Mathri.Atan.F32.CR.CellPoly.Gen.W E H "mathri_atanf_in"

/-- **`mathri_atanf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : AtanSpec32In (fn.runM m) :=
  atInCPFn_spec Mathri.Atan.F32.CR.CellPoly.Gen.ok Mathri.TMD.atanf_cell excOK cover hashOK _ m

/-- The enclosure. -/
def certified : CertifiedAtanfIn where
  fn := fn
  theorem_ := "Mathri.Atan.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_atanf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := atanfIn
  onRun f := AtanSpec32In f
  promise_iff f := by
    show AtanSpec32In f.run ↔ AtanSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Atan.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Atan.F32.IN.Gen.spec"

end Mathri.Atan.F32.IN.Gen
