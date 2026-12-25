/-
`mathri_log_in`, the strict enclosure of the binary64 `log`: the kernel of `mathri_log_cr`'s first stage
with the neighbour test (`Mathri.Log.lfInQFn`), and `Mathri.Log.F64.IN.Inst.full` as the slow path, which
alone needs the axiom `Mathri.TMD.log_in_tmd`.
-/
module

public import Mathri.Log.F64.IN.Quick
public import Mathri.Log.F64.KerData
public import Mathri.Log.F64.IN.Inst
public import Mathri.Log.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Log.F64.IN.Gen

open Mathri.Log Mathri.Log.LFN Mathri.Log Mathri.Log.F64.CR

set_option maxRecDepth 100000 in
/-- At `x = 1`, whose result is exact, the neighbour test fails. -/
theorem one : lfInOneOK true FastData.P = true := by decide +kernel

/-- The enclosure. -/
def certified : CertifiedLogIn where
  fn := lfInQFn true FastData.P Inst.full.fn "log_in_full" "mathri_log_in"
  theorem_ := "Mathri.Log.F64.IN.Gen.certified"
  sound := lfInQFn_log FastData.all KerData.width one Inst.full.sound _ _

set_option maxRecDepth 100000 in
theorem oneN : lfInOneOKN true FastData.P CR.NoFma.Data.N = true := by decide +kernel

/-- The FMA-free variant, on the kernel without FMA, with the FMA-free slow path. -/
def noFma : CertifiedLogIn where
  fn := lfInQFnN true FastData.P CR.NoFma.Data.N Inst.inNoFma.fn "log_in_full_nf" "mathri_log_in"
  theorem_ := "Mathri.Log.F64.IN.Gen.noFma"
  sound := lfInQFnN_log CR.NoFma.Data.all oneN Inst.inNoFma.sound _ _

end Mathri.Log.F64.IN.Gen
