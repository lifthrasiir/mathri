/-
`mathri_acosf_cr` with FMA (docs/atanf.md, "CellPoly"): the binary32 `acos` on the square-root
reduction with the polynomial of the binary64 `asin`, correctly rounded in every rounding mode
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
private theorem nearEval_nearest : asqAcosNearEval .nearest E Mathri.TMD.acosfCellNear = true := by
  simp only [asqAcosNearEval, Mathri.TMD.acosfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAcosNearEval, asqAcosKerM, asqAcosK, asqAcosC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.Atan.F32.CR.CellPoly.AcosGen.E, Mathri.TMD.acosfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_nearestAway : asqAcosNearEval .nearestAway E Mathri.TMD.acosfCellNear = true := by
  simp only [asqAcosNearEval, Mathri.TMD.acosfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAcosNearEval, asqAcosKerM, asqAcosK, asqAcosC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.Atan.F32.CR.CellPoly.AcosGen.E, Mathri.TMD.acosfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_towardZero : asqAcosNearEval .towardZero E Mathri.TMD.acosfCellNear = true := by
  simp only [asqAcosNearEval, Mathri.TMD.acosfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAcosNearEval, asqAcosKerM, asqAcosK, asqAcosC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.Atan.F32.CR.CellPoly.AcosGen.E, Mathri.TMD.acosfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_up : asqAcosNearEval .up E Mathri.TMD.acosfCellNear = true := by
  simp only [asqAcosNearEval, Mathri.TMD.acosfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAcosNearEval, asqAcosKerM, asqAcosK, asqAcosC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.Atan.F32.CR.CellPoly.AcosGen.E, Mathri.TMD.acosfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_down : asqAcosNearEval .down E Mathri.TMD.acosfCellNear = true := by
  simp only [asqAcosNearEval, Mathri.TMD.acosfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAcosNearEval, asqAcosKerM, asqAcosK, asqAcosC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.Atan.F32.CR.CellPoly.AcosGen.E, Mathri.TMD.acosfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_away : asqAcosNearEval .away E Mathri.TMD.acosfCellNear = true := by
  simp only [asqAcosNearEval, Mathri.TMD.acosfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAcosNearEval, asqAcosKerM, asqAcosK, asqAcosC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.Atan.F32.CR.CellPoly.AcosGen.E, Mathri.TMD.acosfCellNear]

theorem nearEval (m : Mathri.IR.Mode) : asqAcosNearEval m E Mathri.TMD.acosfCellNear = true := by
  cases m
  exacts [nearEval_nearest, nearEval_nearestAway, nearEval_towardZero, nearEval_up,
    nearEval_down, nearEval_away]

theorem ok : ACQOK E Mathri.TMD.acosfCellNear :=
  ⟨Mathri.Atan.F32.CR.CellPoly.AcosGen.excOK, nearEval⟩

/-- `mathri_acosf_cr`. -/
def fn : Mathri.IR.Fn1 := acosSqCFn E H "mathri_acosf_cr"

/-- **`mathri_acosf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acosf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AcosSpec32RM m (fn.runM m) :=
  acosSqCFn_spec ok Mathri.TMD.acosf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _ m

/-- `mathri_acosf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.acosf`). -/
def cr : CertifiedAcosfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.CellPoly.SqAcosGen.cr"
  sound := acosSqCFn_cr ok Mathri.TMD.acosf_cell
    (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _
