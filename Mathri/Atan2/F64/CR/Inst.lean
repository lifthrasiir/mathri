/-
The correctly rounded binary64 `atan2`: `mathri_atan2_cr` (`Mathri.Atan2.atan2Fn` with the tiny
branch `a2TinyIR` and the tail `a2TailCRIR`) on the fast path of the binary64 `atan_cr`
(`Mathri.Atan.F64.CR.FastData`) and the accurate path of `Mathri.Atan2.F64.CR.AccData`, with FMA
and without (`…NoFma`). It can fail (`Mathri.IR.Exp.fail`): `sound` and `noFail` rest on the axiom
`Mathri.TMD.atan2_tmd`; `exact`, that a run that does not fail is correctly rounded, on none.
-/
module

public import Mathri.Atan2.F64.CR.AccData
public import Mathri.Atan2.F64.CR.Spec
public import Mathri.Atan2.Promise
public import Mathri.Atan.F64.CR.FastData

@[expose] public section

namespace Mathri.Atan2.F64.CR.Inst

open Mathri.IR Mathri.Atan2 FloatLib.Floats

/-- The accurate path's data fit its word program. -/
theorem lin : A2LinOK AccData.D = true := by decide +kernel

/-- The accurate path's word program, built once (a constant) and shared by both programs. -/
def accWBody : Exp [.u64, .u64, .u64] .u64 := a2AccWIR AccData.D

theorem accWBody_nf (ρ : Env [.u64, .u64, .u64]) :
    accWBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  a2AccWIR_nf _ _ ρ

theorem hK : Mathri.Atan.A64K2OK Mathri.Atan.F64.CR.FastData.W :=
  Mathri.Atan.a64K2_ok Mathri.Atan.F64.CR.FastData.inst

theorem tiny_nf {Γ' : List Ty} (ρ : Env (Tiny64Ctx Γ')) :
    a2TinyIR.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Exp.failsP_of_hasFail _ _ rfl ρ

/-- The certificate of `mathri_atan2_cr` around the tail with or without FMA. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2CR where
  fn := atan2Fn a2TinyIR (a2TailCRIR fm Mathri.Atan.F64.CR.FastData.W accWBody) "mathri_atan2_cr"
  theorem_ := theorem_
  sound := by
    rw [funext₂ (atan2Fn_run (a2TinyIR_ok _) (a2TailCRIR_ok _ _ accWBody) _)]
    exact atan2CR_sound hK AccData.inst lin
  noFail := fun y x => by
    rw [atan2Fn_fails tiny_nf (a2TailCRIR_fails _ _ accWBody accWBody_nf)]
    exact atan2CR_noFail hK AccData.inst lin y x
  exact := fun y x hf hy hx hy0 hx0 => by
    rw [atan2Fn_fails tiny_nf (a2TailCRIR_fails _ _ accWBody accWBody_nf)] at hf
    rw [atan2Fn_run (a2TinyIR_ok _) (a2TailCRIR_ok _ _ accWBody)]
    exact atan2CR_exact hK AccData.inst lin hf hy hx hy0 hx0

/-- `mathri_atan2_cr` with FMA. -/
def atan2_cr : CertifiedAtan2CR := cert true "Mathri.Atan2.F64.CR.Inst.atan2_cr"

/-- `mathri_atan2_cr` without FMA. -/
def atan2_crNoFma : CertifiedAtan2CR := cert false "Mathri.Atan2.F64.CR.Inst.atan2_crNoFma"

end Mathri.Atan2.F64.CR.Inst
