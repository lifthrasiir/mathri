/-
`mathri_logisticf_in`, `mathri_log1pexpf_in` and `mathri_logitf_in`: the strict enclosures, on the
values and the axioms of the correctly rounded programs (`Mathri.Special.Logistic.F32.CR.Inst`).
`mathri_logisticf_in` keeps its promise in every rounding mode (`logisticfIn_mode`, `any`,
`anyNoFma`): the C runs it without the rounding-mode guard.
-/
module

public import Mathri.Special.Logistic.F32.CR.Inst
public import Mathri.Special.Logistic.Promise
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Special.Logistic.F32.IN.Inst

open Mathri.Special.Logistic Mathri.Special.Logistic.F32 F32.CR.Data F32.CR.Inst

/-- The program of `mathri_logisticf_in`, with FMA (`f`) or without. -/
def logisticfFn (f : Bool) : Mathri.IR.Fn1I :=
  logisticInFn (expFn f) logisticX logisticH "mathri_logisticf_in"

/-- **`mathri_logisticf_in` keeps its promise in every rounding mode**, with FMA or without, under
`Mathri.TMD.logisticf_cell`. -/
theorem logisticfIn_mode (f : Bool) (m : Mathri.IR.Mode) :
    Spec32In DomAll logistic LogisticEnds32 ((logisticfFn f).runM m) := by
  unfold logisticfFn
  rw [logisticInFn_runM _ _ logisticHash]
  exact lg_in m (expFn_relW f m) Mathri.TMD.logisticf_cell logisticExc logisticCover logisticBelow

/-- `mathri_logisticf_in`, with FMA (`f`) or without. -/
def logisticfIn (f : Bool) : Certified32In DomAll logistic LogisticEnds32 where
  fn := logisticfFn f
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.Inst.logisticf_in"
    else "Mathri.Special.Logistic.F32.IN.Inst.logisticf_inNoFma"
  sound := (logisticfFn f).runM_nearest ▸ logisticfIn_mode f .nearest

def logisticf_in : Certified32In DomAll logistic LogisticEnds32 := logisticfIn true
def logisticf_inNoFma : Certified32In DomAll logistic LogisticEnds32 := logisticfIn false

/-- `mathri_logisticf_in` with FMA (`f`) or without, in every rounding mode; `implThm` names the
program as the registry lists it. -/
def anyOf (f : Bool) (implThm : String) : AnyModeIn where
  F := Mathri.Special.Logistic.logisticfIn
  onRun g := Spec32In DomAll logistic LogisticEnds32 g
  promise_iff g := by
    show Spec32In DomAll logistic LogisticEnds32 g.run ↔
      Spec32In DomAll logistic LogisticEnds32 (g.runM .nearest)
    rw [g.runM_nearest]
  fn := logisticfFn f
  implThm := implThm
  anyMode := logisticfIn_mode f
  theorem_ := "Mathri.Special.Logistic.F32.IN.Inst.logisticfIn_mode"

def any : AnyModeIn := anyOf true "Mathri.Special.Logistic.F32.IN.Inst.logisticf_in"
def anyNoFma : AnyModeIn := anyOf false "Mathri.Special.Logistic.F32.IN.Inst.logisticf_inNoFma"

/-- `mathri_log1pexpf_in`, with FMA (`f`) or without. -/
def log1pexpfIn (f : Bool) : Certified32In DomAll log1pexp Log1pexpEnds32 where
  fn := log1pexpInFn (expFn f) (log1pFn f) log1pexpX log1pexpH "mathri_log1pexpf_in"
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.Inst.log1pexpf_in"
    else "Mathri.Special.Logistic.F32.IN.Inst.log1pexpf_inNoFma"
  sound := by
    rw [log1pexpInFn_run (expFn f) (log1pFn f) log1pexpHash]
    exact sp_in (expFn_rel f) (log1pFn_rel f) Mathri.TMD.log1pexpf_cell log1pexpExc log1pexpCover

def log1pexpf_in : Certified32In DomAll log1pexp Log1pexpEnds32 := log1pexpfIn true
def log1pexpf_inNoFma : Certified32In DomAll log1pexp Log1pexpEnds32 := log1pexpfIn false

/-- The program behind the front of `mathri_logitf_in`, on `log1p` of the quotient. -/
def logitfInSlow (f : Bool) : Certified32In DomUnit logit LogitEnds32 where
  fn := logitInFn (log1pFn f) logitX logitH "mathri_logitf_in"
  theorem_ := "Mathri.Special.Logistic.F32.IN.Inst.logitfInSlow"
  sound := by
    rw [logitInFn_run (log1pFn f) logitHash]
    exact lt_in (log1pFn_rel f) Mathri.TMD.logitf_cell logitExc logitCover

/-- `mathri_logitf_in`, with FMA (`f`) or without. -/
def logitfIn (f : Bool) : Certified32In DomUnit logit LogitEnds32 where
  fn := logitFrontInFn f (if f then "logitf_in_slow" else "logitf_in_slow_nofma") (logitfInSlow f).fn
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.Inst.logitf_in"
    else "Mathri.Special.Logistic.F32.IN.Inst.logitf_inNoFma"
  sound := by
    rw [logitFrontInFn_run]
    exact front_in f (logitfInSlow f).sound

def logitf_in : Certified32In DomUnit logit LogitEnds32 := logitfIn true
def logitf_inNoFma : Certified32In DomUnit logit LogitEnds32 := logitfIn false

end Mathri.Special.Logistic.F32.IN.Inst
