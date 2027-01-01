/-
`mathri_exp2f_in`, the strict enclosure of `2^x` in every rounding mode under the axiom of
`mathri_exp2f_cr`, `Mathri.TMD.exp2f_cell` (`Mathri.Exp2.e2InCPFn_spec`): the kernel of
`mathri_exp2f_cr` (`Mathri.Exp2.F32.CR.Gen`) inside the interval shell, with the exceptions and
the hard inputs of `mathri_exp2f_cr` listed with a binary64 inside the cell of `2^x` (the cell's
midpoint). The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Exp2.F32.IN.CellSpec
public import Mathri.Exp2.F32.CR.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Exp2.Promise

@[expose] public section

namespace Mathri.Exp2.F32.IN.Gen

open Mathri.Exp2 Mathri.CellPoly

/-- The exceptions of `mathri_exp2f_cr`, then its hard inputs with the midpoints of their cells. -/
def E : List (ℕ × ℕ) :=
  Mathri.Exp2.F32.CR.Gen.E ++ [(0xb50a7fae, 0x3fefffff38000000), (0xbc768e1a, 0x3fefaafe98000000)]

/-- The perfect hash of the exceptions' words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x50217bc7#32, 4⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excOK : cpExcOK E Mathri.TMD.exp2fCellNear = true := by decide +kernel

theorem cover : (Mathri.Exp2.F32.CR.Gen.hard.map Prod.fst ++ Mathri.Exp2.F32.CR.Gen.E.map Prod.fst).all
    (fun w => (E.map Prod.fst).contains w) = true := by decide +kernel

/-- `mathri_exp2f_in`. -/
def fn : Mathri.IR.Fn1I := e2InCPFn Mathri.Exp2.F32.CR.Gen.W E H "mathri_exp2f_in"

/-- **`mathri_exp2f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp2Spec32In (fn.runM m) :=
  e2InCPFn_spec Mathri.Exp2.F32.CR.Gen.ok Mathri.TMD.exp2f_cell excOK cover hashOK _ m

/-- The enclosure. -/
def certified : CertifiedExp2fIn where
  fn := fn
  theorem_ := "Mathri.Exp2.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp2f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := exp2fIn
  onRun f := Exp2Spec32In f
  promise_iff f := by
    show Exp2Spec32In f.run ↔ Exp2Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp2.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp2.F32.IN.Gen.spec"

end Mathri.Exp2.F32.IN.Gen
