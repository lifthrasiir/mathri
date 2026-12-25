/-
`mathri_logisticf_cr`, `mathri_log1pexpf_cr` and `mathri_logitf_cr` (docs/logistic.md): correctly
rounded in round-to-nearest under the axioms of `Mathri.Special.Logistic.F32.CR.TMD`, on the FMA-free
binary64 `e^x` and `log(1 + x)` of `mathri_exp_p0` and `mathri_log1p_p0`. The directed modes run the
interval versions (`Mathri.Special.Logistic.F32.IN.Inst`). No program has an FMA: each serves both ladders.
-/
module

public import Mathri.Special.Logistic.F32.Shell
public import Mathri.Special.Logistic.F32.CR.Data
public import Mathri.Exp.F64.Inst
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Logistic.F32.CR.Inst

open Mathri.Special.Logistic Data

/-- The binary64 `e^x` and `log(1 + x)`. -/
abbrev E : Mathri.IR.Fn1D := Mathri.Exp.F64.Inst.p0NoFma.fn
abbrev L : Mathri.IR.Fn1D := Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.fn

/-- `mathri_logisticf_cr`. -/
def logisticf_cr : Certified32CR DomAll logistic LogisticEnds32 where
  fn := logisticCRFn E logisticX logisticH "mathri_logisticf_cr"
  theorem_ := "Mathri.Special.Logistic.F32.CR.Inst.logisticf_cr"
  sound := by
    rw [logisticCRFn_run E logisticHash]
    exact lg_cr Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.TMD.logisticf_cell logisticExc logisticCover

/-- `mathri_log1pexpf_cr`. -/
def log1pexpf_cr : Certified32CR DomAll log1pexp Log1pexpEnds32 where
  fn := log1pexpCRFn E L log1pexpX log1pexpH "mathri_log1pexpf_cr"
  theorem_ := "Mathri.Special.Logistic.F32.CR.Inst.log1pexpf_cr"
  sound := by
    rw [log1pexpCRFn_run E L log1pexpHash]
    exact sp_cr Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound
      Mathri.TMD.log1pexpf_cell log1pexpExc log1pexpCover

/-- `mathri_logitf_cr`. -/
def logitf_cr : Certified32CR DomUnit logit LogitEnds32 where
  fn := logitCRFn L logitX logitH "mathri_logitf_cr"
  theorem_ := "Mathri.Special.Logistic.F32.CR.Inst.logitf_cr"
  sound := by
    rw [logitCRFn_run L logitHash]
    exact lt_cr Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound Mathri.TMD.logitf_cell logitExc logitCover

end Mathri.Special.Logistic.F32.CR.Inst
