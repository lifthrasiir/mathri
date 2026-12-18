/-
`mathri_asinf_cr` with FMA (docs/atanf.md, "CellPoly"): the binary32 `asin` on the square-root
reduction with the polynomial of the binary64 `asin`, correctly rounded in every rounding mode
under `Mathri.TMD.asinf_cell` (`Mathri.Atan.F32.CR.CellPoly.SqAsinSpec`). The exceptions are
those of the earlier kernel (`Mathri.Atan.F32.CR.CellPoly.AsinGen`): at `±0x3f083a1a` the kernel
falls on the midpoint above `|arcsin x|`, which rounds right in every mode but which the check of
the directed modes (`acpInCellM`) does not admit.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.AsinGen
public import Mathri.Atan.F32.CR.CellPoly.SqAsinSpec

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly.SqAsinGen

open Mathri.Atan Mathri.F64 Mathri.CellPoly Mathri.Atan.F64.P0.SqData

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
abbrev E : List (ℕ × ℕ) := Mathri.Atan.F32.CR.CellPoly.AsinGen.E

/-- The perfect hash of the exceptions' words. -/
abbrev H : Mathri.IR.ExHash := Mathri.Atan.F32.CR.CellPoly.AsinGen.H

set_option maxRecDepth 100000 in
private theorem nearEval_nearest : asqAsinNearEval .nearest E Mathri.TMD.asinfCellNear = true := by
  simp only [asqAsinNearEval, Mathri.TMD.asinfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAsinNearEval, asqAsinKerM, asqAsinK, asqAsinC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q, Mathri.Atan.F32.CR.CellPoly.AsinGen.E,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.TMD.asinfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_nearestAway : asqAsinNearEval .nearestAway E Mathri.TMD.asinfCellNear = true := by
  simp only [asqAsinNearEval, Mathri.TMD.asinfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAsinNearEval, asqAsinKerM, asqAsinK, asqAsinC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q, Mathri.Atan.F32.CR.CellPoly.AsinGen.E,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.TMD.asinfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_towardZero : asqAsinNearEval .towardZero E Mathri.TMD.asinfCellNear = true := by
  simp only [asqAsinNearEval, Mathri.TMD.asinfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAsinNearEval, asqAsinKerM, asqAsinK, asqAsinC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q, Mathri.Atan.F32.CR.CellPoly.AsinGen.E,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.TMD.asinfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_up : asqAsinNearEval .up E Mathri.TMD.asinfCellNear = true := by
  simp only [asqAsinNearEval, Mathri.TMD.asinfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAsinNearEval, asqAsinKerM, asqAsinK, asqAsinC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q, Mathri.Atan.F32.CR.CellPoly.AsinGen.E,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.TMD.asinfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_down : asqAsinNearEval .down E Mathri.TMD.asinfCellNear = true := by
  simp only [asqAsinNearEval, Mathri.TMD.asinfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAsinNearEval, asqAsinKerM, asqAsinK, asqAsinC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q, Mathri.Atan.F32.CR.CellPoly.AsinGen.E,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.TMD.asinfCellNear]

set_option maxRecDepth 100000 in
private theorem nearEval_away : asqAsinNearEval .away E Mathri.TMD.asinfCellNear = true := by
  simp only [asqAsinNearEval, Mathri.TMD.asinfCellNear, List.all_cons, List.all_nil, Bool.and_true]
  float_decide [asqAsinNearEval, asqAsinKerM, asqAsinK, asqAsinC, asqKerM, asqPolyM, asqLo, asqPos, acpInCellM, extM, f64w, wAsqHalf, wAsqMHalf, wAsqOne, wAsqMOne, wAsqTwo, wAsqMTwo, wAsqMPi2, wAsqZero, wACPPi2, wArcPi,
    wC0, wC1, wC2, wC3, wC4, wC5, wC6, wC7, wC8, wC9, wC10, wC11, wC12, wC13, g25Q, Mathri.Atan.F32.CR.CellPoly.AsinGen.E,
    FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode.negate,
    Mathri.TMD.asinfCellNear]

theorem nearEval (m : Mathri.IR.Mode) : asqAsinNearEval m E Mathri.TMD.asinfCellNear = true := by
  cases m
  exacts [nearEval_nearest, nearEval_nearestAway, nearEval_towardZero, nearEval_up,
    nearEval_down, nearEval_away]

theorem ok : ASQOK E Mathri.TMD.asinfCellNear :=
  ⟨Mathri.Atan.F32.CR.CellPoly.AsinGen.excOK, nearEval⟩

/-- `mathri_asinf_cr`. -/
def fn : Mathri.IR.Fn1 := asinSqCFn E H "mathri_asinf_cr"

/-- **`mathri_asinf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AsinSpec32RM m (fn.runM m) :=
  asinSqCFn_spec ok Mathri.TMD.asinf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _ m

/-- `mathri_asinf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.asinf`). -/
def cr : CertifiedAsinfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.CellPoly.SqAsinGen.cr"
  sound := asinSqCFn_cr ok Mathri.TMD.asinf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _
