/-
`mathri_acosf_cr` with or without FMA (docs/atanf.md, "CellPoly"): the binary32 `acos` on the square-root
reduction with a rational function or the polynomial of the binary64 `asin`, correctly rounded in every rounding mode
under `Mathri.TMD.acosf_cell` (`Mathri.Atan.F32.CR.CellPoly.SqAcosSpec`). The two exceptions are
those of the earlier kernel (`Mathri.Atan.F32.CR.CellPoly.AcosGen`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.AcosGen
public import Mathri.Atan.F32.CR.CellPoly.SqAcosSpec

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly.SqAcosGen

open Mathri.Atan Mathri.F64 Mathri.CellPoly Mathri.Atan.F64.P0.SqData

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
abbrev E : List (ℕ × ℕ) := Mathri.Atan.F32.CR.CellPoly.AcosGen.E

/-- The perfect hash of the exceptions' words. -/
abbrev H : Mathri.IR.ExHash := Mathri.Atan.F32.CR.CellPoly.AcosGen.H

set_option maxRecDepth 100000 in
theorem nearEval (m : Mathri.IR.Mode) : asqAcosNearEval false m E Mathri.TMD.acosfCellNear = true := by
  cases m <;> decide +kernel

theorem ok : ACQOK false E Mathri.TMD.acosfCellNear :=
  ⟨Mathri.Atan.F32.CR.CellPoly.AcosGen.excOK, nearEval⟩

/-- `mathri_acosf_cr`. -/
def fn : Mathri.IR.Fn1 := acosSqCFn false E H "mathri_acosf_cr"

/-- **`mathri_acosf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acosf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AcosSpec32RM m (fn.runM m) :=
  acosSqCFn_spec false ok Mathri.TMD.acosf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _ m

/-- `mathri_acosf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.acosf`). -/
def cr : CertifiedAcosfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.CellPoly.SqAcosGen.cr"
  sound := acosSqCFn_cr false ok Mathri.TMD.acosf_cell
    (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _

namespace NoFma

set_option maxRecDepth 100000 in
theorem nearEval (m : Mathri.IR.Mode) : asqAcosNearEval true m E Mathri.TMD.acosfCellNear = true := by
  cases m <;> decide +kernel

theorem ok : ACQOK true E Mathri.TMD.acosfCellNear :=
  ⟨Mathri.Atan.F32.CR.CellPoly.AcosGen.excOK, nearEval⟩

/-- `mathri_acosf_cr`. -/
def fn : Mathri.IR.Fn1 := acosSqCFn true E H "mathri_acosf_cr"

/-- **`mathri_acosf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acosf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AcosSpec32RM m (fn.runM m) :=
  acosSqCFn_spec true ok Mathri.TMD.acosf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _ m

/-- `mathri_acosf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.acosf`). -/
def cr : CertifiedAcosfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.CellPoly.SqAcosGen.NoFma.cr"
  sound := acosSqCFn_cr true ok Mathri.TMD.acosf_cell
    (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _

end NoFma
