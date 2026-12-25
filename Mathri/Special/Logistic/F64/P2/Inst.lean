/-
`mathri_logistic_p2`, `mathri_log1pexp_p2` and `mathri_logit_p2` (docs/logistic.md): within `2^2` ulp
in round-to-nearest with no axiom, on the FMA-free binary64 `mathri_exp_p0`, `mathri_log1p_p0` and
`mathri_log_p0` (`Mathri.Special.Logistic.F64.Fn`). No program has an FMA: each serves both ladders.
-/
module

public import Mathri.Special.Logistic.F64.Fn
public import Mathri.Exp.F64.Inst
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log.F64.Inst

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

/-- `mathri_logit_p2`. -/
def logit_p2 : Certified64 DomUnit logit LogitEnds64 where
  fn := logitFn Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.fn Mathri.Log.F64.Inst.p0NoFma.fn
    "mathri_logit_p2"
  p := 2
  theorem_ := "Mathri.Special.Logistic.F64.P2.Inst.logit_p2"
  sound := by
    rw [logitFn_run]
    exact lt64_spec Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound Mathri.Log.F64.Inst.p0NoFma.sound

end Mathri.Special.Logistic.F64.P2.Inst
