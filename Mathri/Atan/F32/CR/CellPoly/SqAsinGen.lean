/-
`mathri_asinf_cr` with or without FMA (docs/atanf.md, "CellPoly"): the binary32 `asin` on the square-root
reduction with a rational function or the polynomial of the binary64 `asin`, correctly rounded in every rounding mode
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
theorem nearEval (m : Mathri.IR.Mode) : asqAsinNearEval false m E Mathri.TMD.asinfCellNear = true := by
  cases m <;> decide +kernel

theorem ok : ASQOK false E Mathri.TMD.asinfCellNear :=
  ⟨Mathri.Atan.F32.CR.CellPoly.AsinGen.excOK, nearEval⟩

/-- `mathri_asinf_cr`. -/
def fn : Mathri.IR.Fn1 := asinSqCFn false E H "mathri_asinf_cr"

/-- **`mathri_asinf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AsinSpec32RM m (fn.runM m) :=
  asinSqCFn_spec false ok Mathri.TMD.asinf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _ m

/-- `mathri_asinf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.asinf`). -/
def cr : CertifiedAsinfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.CellPoly.SqAsinGen.cr"
  sound := asinSqCFn_cr false ok Mathri.TMD.asinf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _

namespace NoFma

set_option maxRecDepth 100000 in
theorem nearEval (m : Mathri.IR.Mode) : asqAsinNearEval true m E Mathri.TMD.asinfCellNear = true := by
  cases m <;> decide +kernel

theorem ok : ASQOK true E Mathri.TMD.asinfCellNear :=
  ⟨Mathri.Atan.F32.CR.CellPoly.AsinGen.excOK, nearEval⟩

/-- `mathri_asinf_cr`. -/
def fn : Mathri.IR.Fn1 := asinSqCFn true E H "mathri_asinf_cr"

/-- **`mathri_asinf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AsinSpec32RM m (fn.runM m) :=
  asinSqCFn_spec true ok Mathri.TMD.asinf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _ m

/-- `mathri_asinf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.asinf`). -/
def cr : CertifiedAsinfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.CellPoly.SqAsinGen.NoFma.cr"
  sound := asinSqCFn_cr true ok Mathri.TMD.asinf_cell (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _

end NoFma
