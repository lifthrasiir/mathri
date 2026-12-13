/-
`mathri_acos_in`, the enclosure of the binary64 `acos` under the axiom `Mathri.TMD.acos_in_tmd`
(`Mathri.Atan.acos64InFn_spec`): the fast path and the data of `mathri_acos_cr`
(`Mathri.Atan.F64.CR.Inst`), and the accurate path with the truncating output (`acos_accurate_in`),
with FMA in the fast path, and without (`acos_inNoFma`).
-/
import Mathri.Atan.F64.CR.Inst
import Mathri.Atan.F64.IN.Spec
import Mathri.Atan.F64.IN.LinAcc

namespace Mathri.Atan.F64.IN.Inst

open Mathri.IR Mathri.Atan Mathri.F64

/-- The accurate path, built once and shared by both programs. -/
def acosBody : Exp [.u64] .f64 := acosAccInIR CR.AccData.D [.u64]

theorem acosCall_ir : ArcAccIR (CR.Inst.accCall "acos_accurate_in" acosBody) (acosAccInF CR.AccData.D) :=
  arc_call_ir _ _ _

theorem accIn : Acos64InAccSpec (acosAccInF CR.AccData.D) := fun x hx hlo hhi =>
  acosAccInF_spec CR.AccData.inst CR.Inst.lin x hx hlo hhi

/-- `mathri_acos_in` with FMA. -/
def acos_in : CertifiedAcosIn where
  fn := acos64InFn true CR.FastData.W (CR.Inst.accCall "acos_accurate_in" acosBody) "mathri_acos_in"
  theorem_ := "Mathri.Atan.F64.IN.Inst.acos_in"
  sound := acos64InFn_spec CR.FastData.inst acosCall_ir accIn _

/-- `mathri_acos_in` without FMA. -/
def acos_inNoFma : CertifiedAcosIn where
  fn := acos64InFn false CR.FastData.W (CR.Inst.accCall "acos_accurate_in" acosBody) "mathri_acos_in"
  theorem_ := "Mathri.Atan.F64.IN.Inst.acos_inNoFma"
  sound := acos64InFn_spec CR.FastData.inst acosCall_ir accIn _

end Mathri.Atan.F64.IN.Inst
