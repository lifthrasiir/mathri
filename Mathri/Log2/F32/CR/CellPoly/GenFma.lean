/-
`mathri_log2f_cr` with FMA (docs/cellpoly.md, docs/log2f.md): the program of
`Mathri.Log2.F32.CR.CellPoly.Gen` with the tail `fma(w, h, Ll)` and Estrin's scheme for `h`
(`Mathri.Log2.cpEstrinM`), correctly rounded in every rounding mode under `Mathri.TMD.log2f_cell`.
The tail keeps the error bound of Horner's scheme (`Mathri.Log2.cpTail_core`), so the coefficients,
the tables, the exceptions and the rational check of the inputs near the grid are those of
`Mathri.Log2.F32.CR.CellPoly.Gen`; only the inputs it evaluates are evaluated again.
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Gen

@[expose] public section

namespace Mathri.Log2.F32.CR.CellPoly.GenFma

open Mathri.Log2 Mathri.F64 Mathri.CellPoly

/-- The coefficient words of `Mathri.Log2.F32.CR.CellPoly.Gen`, with FMA. -/
def C : CPWords := { Gen.C with fma := true }

theorem hardEval (m : Mathri.IR.Mode) : lcpHardEval m (lcpKerM m Gen.W C) Gen.hard = true :=
  rfl

theorem ok : LCPOK Gen.W C Gen.c Gen.E Mathri.TMD.log2fCellNear Gen.red Gen.hard :=
  ⟨Gen.tab, ⟨Gen.inst.dec, Gen.inst.bnd⟩,
    Gen.poly, Gen.nearOK, Gen.excOK, Gen.hardCell, hardEval⟩

/-- `mathri_log2f_cr` with FMA. -/
def fn : Mathri.IR.Fn1 := lcpFn Gen.W C Gen.E Gen.H "mathri_log2f_cr"

/-- **`mathri_log2f_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.log2f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log2Spec32RM m (fn.runM m) :=
  lcpFn_spec ok Gen.hashOK Mathri.TMD.log2f_cell _ m

/-- `mathri_log2f_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog2fCR where
  fn := fn
  theorem_ := "Mathri.Log2.F32.CR.CellPoly.GenFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log2Spec32CR_of_RM (spec .nearest)
