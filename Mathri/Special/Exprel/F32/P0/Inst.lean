/-
`mathri_exprelf_p0`, `mathri_log1mexpf_p0`, `mathri_log1pmxf_p0` and `mathri_sqrt1pm1f_p0`
(docs/exprel.md), on the FMA-free binary64 `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0`. No
program has an FMA: each serves both ladders.
-/
module

public import Mathri.Special.Exprel.F32.P0.Spec
public import Mathri.Exp.F64.Inst
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.Exprel.F32.P0.Inst

open Mathri.Special.Exprel

/-- The binary64 `e^x`, `log(1 + x)` and `log x`. -/
abbrev E : Mathri.IR.Fn1D := Mathri.Exp.F64.Inst.p0NoFma.fn
abbrev L : Mathri.IR.Fn1D := Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.fn
abbrev G : Mathri.IR.Fn1D := Mathri.Log.F64.Inst.p0NoFma.fn

/-- `mathri_exprelf_p0`. -/
def exprelf_p0 : Certified32 ExDom exprel ExEnds where
  fn := exprelFn E "mathri_exprelf_p0"
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.Inst.exprelf_p0"
  sound := by rw [exprelFn_run]; exact ex_spec Mathri.Exp.F64.Inst.p0NoFma.sound

/-- `mathri_log1mexpf_p0`. -/
def log1mexpf_p0 : Certified32 LmDom log1mexp LmEnds where
  fn := log1mexpFn E L G "mathri_log1mexpf_p0"
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.Inst.log1mexpf_p0"
  sound := by
    rw [log1mexpFn_run]
    exact lm_spec Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound
      Mathri.Log.F64.Inst.p0NoFma.sound

/-- `mathri_log1pmxf_p0`. -/
def log1pmxf_p0 : Certified32 LpDom log1pmx LpEnds where
  fn := log1pmxFn L "mathri_log1pmxf_p0"
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.Inst.log1pmxf_p0"
  sound := by rw [log1pmxFn_run]; exact lp_spec Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound

/-- `mathri_sqrt1pm1f_p0`. -/
def sqrt1pm1f_p0 : Certified32 SqDom sqrt1pm1 SqEnds where
  fn := sqrt1pm1Fn "mathri_sqrt1pm1f_p0"
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.Inst.sqrt1pm1f_p0"
  sound := by rw [sqrt1pm1Fn_run]; exact sq_spec

end Mathri.Special.Exprel.F32.P0.Inst
