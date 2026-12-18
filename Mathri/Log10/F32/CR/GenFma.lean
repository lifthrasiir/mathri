/-
`mathri_log10f_cr` with FMA (docs/cellpoly.md, docs/log10f.md): the program of
`Mathri.Log10.F32.CR.Gen` with the tail `fma(w, h, Ll)` and Estrin's scheme for `h`
(`Mathri.Log2.cpEstrinM`), correctly rounded in every rounding mode under `Mathri.TMD.log10f_cell`.
The tail keeps the error bound of Horner's scheme (`Mathri.Log2.cpTail_core`), so the coefficients,
the tables, the exceptions and the rational check of the inputs near the grid are those of
`Mathri.Log10.F32.CR.Gen`; only the inputs it evaluates are evaluated again.
-/
module

public import Mathri.Log10.F32.CR.Gen

@[expose] public section

namespace Mathri.Log10.F32.CR.GenFma

open Mathri.Log10 Mathri.Log2 Mathri.F64 Mathri.CellPoly

/-- The coefficient words of `Mathri.Log10.F32.CR.Gen`, with FMA. -/
def C : CPWords := { Gen.C with fma := true }

set_option maxRecDepth 100000 in
/-- The inputs that `Mathri.Log10.F32.CR.Gen` evaluates round as they should with FMA too. -/
theorem hardEval (m : Mathri.IR.Mode) : lcpHardEval m (lgcpKerM m Gen.W C) Gen.hard = true := by
  cases m <;> decide +kernel

theorem ok : LgCPOK Gen.W C Gen.c Gen.E Mathri.TMD.log10fCellNear Gen.red Gen.hard :=
  ⟨Gen.tab, ⟨Gen.inst.dec, Gen.inst.bnd⟩,
    Gen.poly, Gen.nearOK, Gen.excOK, Gen.hardCell, hardEval, Gen.exNear⟩

/-- `mathri_log10f_cr` with FMA. -/
def fn : Mathri.IR.Fn1 := lgcpFn Gen.W C (Gen.E ++ exactE) Gen.H "mathri_log10f_cr"

/-- **`mathri_log10f_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.log10f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log10Spec32RM m (fn.runM m) :=
  lgcpFn_spec ok Gen.hashOK Mathri.TMD.log10f_cell _ m

/-- `mathri_log10f_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog10fCR where
  fn := fn
  theorem_ := "Mathri.Log10.F32.CR.GenFma.cr"
  sound :=
    (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log10Spec32CR_of_RM (spec .nearest)
