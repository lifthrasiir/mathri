/-
The binary64 `atan2_in`: `mathri_atan2_in` (`Mathri.Atan2.atan2InFn`) on the fast path of the
binary64 `atan_cr` (`Mathri.Atan.F64.CR.FastData`) and the accurate path of
`Mathri.Atan2.F64.CR.AccData` with the truncating output, with FMA and without (`…NoFma`). Its
promise rests on the axiom `Mathri.TMD.atan2_in_tmd`.
-/
module

public import Mathri.Atan2.F64.IN.AccSpec
public import Mathri.Atan2.F64.CR.Inst

@[expose] public section

namespace Mathri.Atan2.F64.IN.Inst

open Mathri.IR Mathri.Atan2 FloatLib.Floats

/-- The accurate path's word program, built once (a constant) and shared by both programs. -/
def accWBody : Exp [.u64, .u64, .u64] .u64 := a2AccInWIR CR.AccData.D

/-- The certificate of `mathri_atan2_in` around the tail with or without FMA. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2In where
  fn := atan2InFn fm Mathri.Atan.F64.CR.FastData.W accWBody "mathri_atan2_in"
  theorem_ := theorem_
  sound := by
    rw [funext₂ (atan2InFn_run (fm := fm) Mathri.Atan.F64.CR.FastData.W accWBody "mathri_atan2_in")]
    exact atan2GIn_spec CR.Inst.hK (a2AccIn_spec CR.AccData.inst CR.Inst.lin)

/-- `mathri_atan2_in` with FMA. -/
def atan2_in : CertifiedAtan2In := cert true "Mathri.Atan2.F64.IN.Inst.atan2_in"

/-- `mathri_atan2_in` without FMA. -/
def atan2_inNoFma : CertifiedAtan2In := cert false "Mathri.Atan2.F64.IN.Inst.atan2_inNoFma"

end Mathri.Atan2.F64.IN.Inst
