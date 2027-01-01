/-
`mathri_log_cr`, the correctly rounded binary64 `log`: the fast path of `Mathri.Log.F64.CR.Quick` in
base `e`, with the data checked in `Mathri.Log.F64.CR.FastData`, in front of the program without one
(`Mathri.Log.F64.Inst.cr`, kept as the work version `mathri_log_cr_base2`), under the axiom of its
accurate path, `Mathri.TMD.log_tmd`. `noFma`: the FMA-free
variant, on the kernel of `Mathri.Log.F64.CR.NoFma.Ker`.
-/
module

public import Mathri.Log.F64.CR.Quick
public import Mathri.Log.F64.CR.FastData
public import Mathri.Log.F64.KerData
public import Mathri.Log.F64.Inst
public import Mathri.Log.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Log.F64.CR.Gen

open Mathri.Log Mathri.Log.LFN Mathri.Log.F64.CR

set_option maxRecDepth 100000 in
theorem one : lfOneOKQ false true FastData.P = true := by decide +kernel

/-- The correctly rounded function. -/
def cr : CertifiedLogCR where
  fn := lf64QFn false true FastData.P F64.Inst.cr.fn "log_slow" "mathri_log_cr"
  theorem_ := "Mathri.Log.F64.CR.Gen.cr"
  sound := lf64QFn_log FastData.all KerData.width one F64.Inst.cr.sound _ _

/-- The program without the fast path, its slow path. -/
def base2 : CertifiedLogCR where
  fn := { F64.Inst.cr.fn with name := "mathri_log_cr_base2" }
  theorem_ := "Mathri.Log.F64.CR.Gen.base2"
  sound := F64.Inst.cr.sound

/-- The FMA-free variant: the fast path on the kernel without FMA, in front of the FMA-free program
without one. -/
def noFma : CertifiedLogCR where
  fn := lf64FnN true FastData.P NoFma.Data.N F64.Inst.crNoFma.fn "log_slow_nf" "mathri_log_cr"
  theorem_ := "Mathri.Log.F64.CR.Gen.noFma"
  sound := lf64FnN_log NoFma.Data.all NoFma.Data.one F64.Inst.crNoFma.sound _ _

end Mathri.Log.F64.CR.Gen
