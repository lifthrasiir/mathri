/-
`mathri_logisticf_in`, `mathri_log1pexpf_in` and `mathri_logitf_in`: the strict enclosures, on the
values and the axioms of the correctly rounded programs (`Mathri.Special.Logistic.F32.CR.Inst`).
-/
module

public import Mathri.Special.Logistic.F32.CR.Inst

@[expose] public section

namespace Mathri.Special.Logistic.F32.IN.Inst

open Mathri.Special.Logistic F32.CR.Data F32.CR.Inst

/-- `mathri_logisticf_in`. -/
def logisticf_in : Certified32In DomAll logistic LogisticEnds32 where
  fn := logisticInFn E logisticX logisticH "mathri_logisticf_in"
  theorem_ := "Mathri.Special.Logistic.F32.IN.Inst.logisticf_in"
  sound := by
    rw [logisticInFn_run E logisticHash]
    exact lg_in Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.TMD.logisticf_cell logisticExc logisticCover

/-- `mathri_log1pexpf_in`. -/
def log1pexpf_in : Certified32In DomAll log1pexp Log1pexpEnds32 where
  fn := log1pexpInFn E L log1pexpX log1pexpH "mathri_log1pexpf_in"
  theorem_ := "Mathri.Special.Logistic.F32.IN.Inst.log1pexpf_in"
  sound := by
    rw [log1pexpInFn_run E L log1pexpHash]
    exact sp_in Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound
      Mathri.TMD.log1pexpf_cell log1pexpExc log1pexpCover

/-- `mathri_logitf_in`. -/
def logitf_in : Certified32In DomUnit logit LogitEnds32 where
  fn := logitInFn L logitX logitH "mathri_logitf_in"
  theorem_ := "Mathri.Special.Logistic.F32.IN.Inst.logitf_in"
  sound := by
    rw [logitInFn_run L logitHash]
    exact lt_in Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound Mathri.TMD.logitf_cell logitExc logitCover

end Mathri.Special.Logistic.F32.IN.Inst
