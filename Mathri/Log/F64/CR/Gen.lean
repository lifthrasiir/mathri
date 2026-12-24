/-
`mathri_log_cr`, the correctly rounded binary64 `log`: the fast path of `Mathri.Log.F64.CR.FastFn` in
base `e`, with the data checked in `Mathri.Log.F64.CR.FastData`, in front of the program without one
(`Mathri.Log.F64.Inst.cr`, kept as the work version `mathri_log_cr_base2`), under the axiom of its
accurate path, `Mathri.TMD.log_tmd`. The FMA-free variant is that program's.
-/
module

public import Mathri.Log.F64.CR.FastData
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Log.F64.CR.Gen

open Mathri.Log Mathri.Log.F64.CR

/-- The correctly rounded function. -/
def cr : CertifiedLogCR where
  fn := lf64Fn true FastData.P F64.Inst.cr.fn "log_slow" "mathri_log_cr"
  theorem_ := "Mathri.Log.F64.CR.Gen.cr"
  sound := lfFn_log FastData.all FastData.one F64.Inst.cr.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLogCR where
  fn := { F64.Inst.cr.fn with name := "mathri_log_cr_base2" }
  theorem_ := "Mathri.Log.F64.CR.Gen.base2"
  sound := F64.Inst.cr.sound

end Mathri.Log.F64.CR.Gen
