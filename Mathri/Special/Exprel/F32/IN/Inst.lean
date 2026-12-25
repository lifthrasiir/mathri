/-
`mathri_log1mexpf_in`: the strict enclosure, on the values and the axiom of the correctly rounded
program (`Mathri.Special.Exprel.F32.CR.Inst`).
-/
module

public import Mathri.Special.Exprel.F32.CellFn
public import Mathri.Special.Exprel.F32.CR.Data
public import Mathri.Special.Exprel.F64.Inst
import Mathri.Special.Exprel.F32.Cell

@[expose] public section

namespace Mathri.Special.Exprel.F32.IN.Inst

open Mathri.Special.Exprel Mathri.Special.Logistic F32.CR.Data

/-- `mathri_log1mexpf_in`. -/
def log1mexpf_in : Certified32In LmDom log1mexp LmEnds where
  fn := log1mexpInFn F64.Inst.log1mexp_frame.fn log1mexpX log1mexpH "mathri_log1mexpf_in"
  theorem_ := "Mathri.Special.Exprel.F32.IN.Inst.log1mexpf_in"
  sound := by
    rw [log1mexpInFn_run _ log1mexpHash]
    exact lm_in F64.Inst.log1mexp_frame.sound Mathri.TMD.log1mexpf_cell log1mexpExc log1mexpCover

end Mathri.Special.Exprel.F32.IN.Inst
