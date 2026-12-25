/-
`mathri_log_p0`: the faithful binary64 `log` on the kernel of `mathri_log_cr`'s first stage
(`Mathri.Log.lfP0Fn`), with `Mathri.Log.F64.Inst.p0` as the slow path. No axiom.
-/
module

public import Mathri.Log.F64.P0.Quick
public import Mathri.Log.F64.KerData
public import Mathri.Log.F64.Inst
public import Mathri.Log.F64.CR.NoFma.Data

@[expose] public section

namespace Mathri.Log.F64.P0.Gen

open Mathri.Log Mathri.Log.LFN Mathri.Log Mathri.Log.F64.CR

/-- The faithful function. -/
def certified : CertifiedLog where
  fn := lfP0Fn true FastData.P F64.Inst.p0.fn "log_p0_full" "mathri_log_p0"
  p := 0
  theorem_ := "Mathri.Log.F64.P0.Gen.certified"
  sound := lfP0Fn_log FastData.all KerData.width FastData.one F64.Inst.p0.sound _ _

/-- The FMA-free variant, on the kernel without FMA. -/
def noFma : CertifiedLog where
  fn := lfP0FnN true FastData.P CR.NoFma.Data.N F64.Inst.p0NoFma.fn "log_p0_full_nf" "mathri_log_p0"
  p := 0
  theorem_ := "Mathri.Log.F64.P0.Gen.noFma"
  sound := lfP0FnN_log CR.NoFma.Data.all CR.NoFma.Data.one F64.Inst.p0NoFma.sound _ _

end Mathri.Log.F64.P0.Gen
