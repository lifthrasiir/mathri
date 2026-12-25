/-
`mathri_log1mexpf_cr` (docs/exprel.md), correctly rounded on the axiom `Mathri.TMD.log1mexpf_cell`,
on the binary64 `mathri_log1mexp_p3`. The program has no FMA and serves both ladders.
-/
module

public import Mathri.Special.Exprel.F32.CellFn
public import Mathri.Special.Exprel.F32.CR.Data
public import Mathri.Special.Exprel.F64.Inst
import Mathri.Special.Exprel.F32.Cell

@[expose] public section

namespace Mathri.Special.Exprel.F32.CR.Inst

open Mathri.Special.Exprel Mathri.Special.Logistic Data

/-- `mathri_log1mexpf_cr`. -/
def log1mexpf_cr : Certified32CR LmDom log1mexp LmEnds where
  fn := log1mexpCRFn F64.Inst.log1mexp_frame.fn log1mexpX log1mexpH "mathri_log1mexpf_cr"
  theorem_ := "Mathri.Special.Exprel.F32.CR.Inst.log1mexpf_cr"
  sound := by
    rw [log1mexpCRFn_run _ log1mexpHash]
    exact lm_cr F64.Inst.log1mexp_frame.sound Mathri.TMD.log1mexpf_cell log1mexpExc log1mexpCover

end Mathri.Special.Exprel.F32.CR.Inst
