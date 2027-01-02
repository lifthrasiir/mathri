/-
`mathri_logisticf_cr`, `mathri_log1pexpf_cr` and `mathri_logitf_cr` (docs/logistic.md): correctly
rounded in round-to-nearest under the axioms of `Mathri.Special.Logistic.F32.CR.TMD`, each with FMA
and without, on the main path of binary64 `e^x` (`Mathri.Special.Logistic.F32.Exp`) and of
`log(1 + t)` (`Mathri.Special.Logistic.F32.Log`). `mathri_logisticf_cr` is moreover correctly
rounded in every rounding mode (`logisticf_isRound`); the directed modes of the other two run the
interval versions (`Mathri.Special.Logistic.F32.IN.Inst`). `mathri_logitf_cr` takes most inputs in
its front, which needs no axiom (`Mathri.Special.Logistic.F32.Front`).
-/
module

public import Mathri.Special.Logistic.F32.Shell
public import Mathri.Special.Logistic.F32.CR.Data
public import Mathri.Special.Logistic.F32.Exp
public import Mathri.Special.Logistic.F32.ExpMode
public import Mathri.Special.Logistic.F32.Log
public import Mathri.Special.Logistic.F32.Front

@[expose] public section

namespace Mathri.Special.Logistic.F32.CR.Inst

open FloatLib.Floats Mathri.Special.Logistic Mathri.Special.Logistic.F32 Data

theorem logisticBelow : excLt18 logisticX = true := by decide +kernel

/-- `mathri_logisticf_cr`, with FMA (`f`) or without. -/
def logisticfCR (f : Bool) : Certified32CR DomAll logistic LogisticEnds32 where
  fn := logisticCRFn (expFn f) logisticX logisticH "mathri_logisticf_cr"
  theorem_ := if f then "Mathri.Special.Logistic.F32.CR.Inst.logisticf_cr"
    else "Mathri.Special.Logistic.F32.CR.Inst.logisticf_crNoFma"
  sound := by
    have e : (logisticCRFn (expFn f) logisticX logisticH "mathri_logisticf_cr").run =
        lgG .nearest ((expFn f).runM .nearest) logisticX (F64.rndM .nearest) cF32 :=
      (funext (Mathri.IR.Fn1.runM_nearest _)).symm.trans (logisticCRFn_runM _ _ logisticHash _)
    rw [e]
    exact lg_cr (expFn_relW f .nearest) Mathri.TMD.logisticf_cell logisticExc logisticCover
      logisticBelow

def logisticf_cr : Certified32CR DomAll logistic LogisticEnds32 := logisticfCR true
def logisticf_crNoFma : Certified32CR DomAll logistic LogisticEnds32 := logisticfCR false

/-- **`mathri_logisticf_cr` is correctly rounded in every rounding mode**, with FMA (`f`) or
without. -/
theorem logisticf_isRound (f : Bool) (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x) :
    Mathri.F32.IsRound m (logistic (Mathri.F32.val x)) ((logisticfCR f).fn.runM m x) := by
  rw [show (logisticfCR f).fn.runM m = lgG m ((expFn f).runM m) logisticX (F64.rndM m) cF32 from
    logisticCRFn_runM _ _ logisticHash _]
  exact lg_rm m (expFn_relW f m) Mathri.TMD.logisticf_cell logisticExc logisticCover logisticBelow hx

/-- `mathri_log1pexpf_cr`, with FMA (`f`) or without. -/
def log1pexpfCR (f : Bool) : Certified32CR DomAll log1pexp Log1pexpEnds32 where
  fn := log1pexpCRFn (expFn f) (log1pFn f) log1pexpX log1pexpH "mathri_log1pexpf_cr"
  theorem_ := if f then "Mathri.Special.Logistic.F32.CR.Inst.log1pexpf_cr"
    else "Mathri.Special.Logistic.F32.CR.Inst.log1pexpf_crNoFma"
  sound := by
    rw [log1pexpCRFn_run (expFn f) (log1pFn f) log1pexpHash]
    exact sp_cr (expFn_rel f) (log1pFn_rel f) Mathri.TMD.log1pexpf_cell log1pexpExc log1pexpCover

def log1pexpf_cr : Certified32CR DomAll log1pexp Log1pexpEnds32 := log1pexpfCR true
def log1pexpf_crNoFma : Certified32CR DomAll log1pexp Log1pexpEnds32 := log1pexpfCR false

/-- The program behind the front of `mathri_logitf_cr` (`Mathri.Special.Logistic.F32.Front`), on
`log1p` of the quotient. -/
def logitfSlow (f : Bool) : Certified32CR DomUnit logit LogitEnds32 where
  fn := logitCRFn (log1pFn f) logitX logitH "mathri_logitf_cr"
  theorem_ := "Mathri.Special.Logistic.F32.CR.Inst.logitfSlow"
  sound := by
    rw [logitCRFn_run (log1pFn f) logitHash]
    exact lt_cr (log1pFn_rel f) Mathri.TMD.logitf_cell logitExc logitCover

/-- `mathri_logitf_cr`, with FMA (`f`) or without. -/
def logitfCR (f : Bool) : Certified32CR DomUnit logit LogitEnds32 where
  fn := logitFrontCRFn f (if f then "logitf_cr_slow" else "logitf_cr_slow_nofma") (logitfSlow f).fn
  theorem_ := if f then "Mathri.Special.Logistic.F32.CR.Inst.logitf_cr"
    else "Mathri.Special.Logistic.F32.CR.Inst.logitf_crNoFma"
  sound := by
    rw [logitFrontCRFn_run]
    exact front_cr f (logitfSlow f).sound

def logitf_cr : Certified32CR DomUnit logit LogitEnds32 := logitfCR true
def logitf_crNoFma : Certified32CR DomUnit logit LogitEnds32 := logitfCR false

end Mathri.Special.Logistic.F32.CR.Inst
