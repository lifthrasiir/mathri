/-
`mathri_logistic_p2`, `mathri_log1pexp_p2` and `mathri_logit_p2` (docs/logistic.md): within `2^2`
ulp in round-to-nearest with no axiom: the first two on the binary64 `mathri_exp_p0` and
`mathri_log1p_p0` (`Mathri.Special.Logistic.F64.Fn`), `logit` the program it runs in every mode
(`AnyMode.ltFn`). `log1pexp` has one program for each ladder, with FMA and without; the other two
have no FMA and serve both.
-/
module

public import Mathri.Special.Logistic.F64.Fn
public import Mathri.Special.Logistic.F64.P2.Front
public import Mathri.Exp.F64.Inst
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit

@[expose] public section

namespace Mathri.Special.Logistic.F64.P2.Inst

open Mathri.Special.Logistic

/-- `mathri_logistic_p2`. -/
def logistic_p2 : Certified64 DomAll logistic LogisticEnds64 where
  fn := logisticFn Mathri.Exp.F64.Inst.p0NoFma.fn "mathri_logistic_p2"
  p := 2
  theorem_ := "Mathri.Special.Logistic.F64.P2.Inst.logistic_p2"
  sound := by
    rw [logisticFn_run]
    exact lg64_spec Mathri.Exp.F64.Inst.p0NoFma.sound

/-- `mathri_log1pexp_p2`. -/
def log1pexp_p2 : Certified64 DomAll log1pexp Log1pexpEnds64 where
  fn := log1pexpFn Mathri.Exp.F64.Inst.p0NoFma.fn Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.fn
    "mathri_log1pexp_p2"
  p := 2
  theorem_ := "Mathri.Special.Logistic.F64.P2.Inst.log1pexp_p2"
  sound := by
    rw [log1pexpFn_run]
    exact sp64_spec Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound

/-- `mathri_log1pexp_p2` with FMA: the composition under one branch, short results outside. -/
def log1pexp_p2Fma : Certified64 DomAll log1pexp Log1pexpEnds64 where
  fn := sp64FrontFn Mathri.Exp.F64.Inst.p0.fn Mathri.Log1p.F64.P0.Inst.log1p_p0.fn
    "mathri_log1pexp_p2"
  p := 2
  theorem_ := "Mathri.Special.Logistic.F64.P2.Inst.log1pexp_p2Fma"
  sound := by
    rw [sp64FrontFn_run]
    exact spFront_spec Mathri.Exp.F64.Inst.p0.sound Mathri.Log1p.F64.P0.Inst.log1p_p0.sound

/-- `mathri_logit_p2`: a program right in every rounding mode. -/
def logit_p2 : Certified64 DomUnit logit LogitEnds64 where
  fn := AnyMode.ltFn true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N "mathri_logit_p2"
  p := 2
  theorem_ := "Mathri.Special.Logistic.F64.P2.Inst.logit_p2"
  sound := (funext (Mathri.IR.Fn1D.runM_nearest _) : _ = _) ▸ AnyMode.ltFn_spec "mathri_logit_p2" .nearest

end Mathri.Special.Logistic.F64.P2.Inst
