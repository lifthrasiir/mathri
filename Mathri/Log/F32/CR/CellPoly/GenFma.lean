/-
`mathri_logf_cr` with FMA (docs/cellpoly.md, docs/logf.md): the program of
`Mathri.Log.F32.CR.CellPoly.Gen` with the tail `fma(w, h, Ll)` and Estrin's scheme for `h`
(`Mathri.Log2.cpEstrinM`), correctly rounded in every rounding mode under `Mathri.TMD.logf_cell`.
The tail keeps the error bound of Horner's scheme (`Mathri.Log2.cpTail_core`), so the coefficients,
the tables, the exceptions and the rational check of the inputs near the grid are those of
`Mathri.Log.F32.CR.CellPoly.Gen`; only the inputs it evaluates are evaluated again.
-/
module

public import Mathri.Log.F32.CR.CellPoly.Gen

@[expose] public section

namespace Mathri.Log.F32.CR.CellPoly.GenFma

open Mathri.Log Mathri.Log2 Mathri.F64 Mathri.CellPoly

/-- The coefficient words of `Mathri.Log.F32.CR.CellPoly.Gen`, with FMA. -/
def C : CPWords := { Gen.C with fma := true }

set_option maxRecDepth 100000 in
/-- The inputs that `Mathri.Log.F32.CR.CellPoly.Gen` evaluates round as they should with FMA too. -/
theorem hardEval (m : Mathri.IR.Mode) : lcpHardEval m (lcpKerEM m Gen.W C) Gen.hard = true := by
  cases m <;> decide +kernel

theorem ok : LCPOKE Gen.W C Gen.c Gen.E Mathri.TMD.logfCellNear Gen.red Gen.hard :=
  ⟨Gen.tab, ⟨Gen.inst.dec, Gen.inst.bnd⟩,
    Gen.poly, Gen.nearOK, Gen.excOK, Gen.hardCell, hardEval⟩

/-- `mathri_logf_cr` with FMA. -/
def fn : Mathri.IR.Fn1 := lcpFnE Gen.W C Gen.E Gen.H "mathri_logf_cr"

/-- **`mathri_logf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.logf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : LogSpec32RM m (fn.runM m) :=
  lcpFnE_spec ok Gen.hashOK Mathri.TMD.logf_cell _ m

/-- `mathri_logf_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLogfCR where
  fn := fn
  theorem_ := "Mathri.Log.F32.CR.CellPoly.GenFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ logSpec32CR_of_RM (spec .nearest)
