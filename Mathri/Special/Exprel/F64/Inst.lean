/-
`mathri_sqrt1pm1_p2`, `mathri_exprel_p3` and `mathri_log1mexp_p3` (docs/exprel.md), on the FMA-free
binary64 `mathri_exp_p0`, `mathri_expm1_p0`, `mathri_log1p_p0` and `mathri_log_p0`. No program has an
FMA: each serves both ladders.
-/
module

public import Mathri.Special.Exprel.F64.Spec
public import Mathri.Exp.F64.Inst
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.Exprel.F64.Inst

open Mathri.Special.Exprel Mathri.Special.Logistic

/-- `mathri_sqrt1pm1_p2`. -/
def sqrt1pm1_p2 : Certified64 SqDom sqrt1pm1 SqEnds64 where
  fn := sqrt1pm1Fn64 "mathri_sqrt1pm1_p2"
  p := 2
  theorem_ := "Mathri.Special.Exprel.F64.Inst.sqrt1pm1_p2"
  sound := by rw [sqrt1pm1Fn64_run]; exact sqD_spec

/-- `mathri_exprel_p3`. -/
def exprel_p3 : Certified64 ExDom64 exprel ExEnds64 where
  fn := exprelFn64 Mathri.Exp.F64.Inst.p0NoFma.fn Mathri.Expm1.F64.P0.Gen.noFma.fn "mathri_exprel_p3"
  p := 3
  theorem_ := "Mathri.Special.Exprel.F64.Inst.exprel_p3"
  sound := by
    rw [exprelFn64_run]
    exact exD_spec Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.Expm1.F64.P0.Gen.noFma.sound

/-- `mathri_log1mexp_p3`. -/
def log1mexp_p3 : Certified64 LmDom log1mexp LmEnds64 where
  fn := log1mexpFn64 Mathri.Exp.F64.Inst.p0NoFma.fn Mathri.Expm1.F64.P0.Gen.noFma.fn
    Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.fn Mathri.Log.F64.Inst.p0NoFma.fn "mathri_log1mexp_p3"
  p := 3
  theorem_ := "Mathri.Special.Exprel.F64.Inst.log1mexp_p3"
  sound := by
    rw [log1mexpFn64_run]
    exact lmD_spec Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.Expm1.F64.P0.Gen.noFma.sound
      Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound Mathri.Log.F64.Inst.p0NoFma.sound

/-- `log1mexp_p3` for the binary32 functions, its parts C functions of their own (`partIR`). -/
def log1mexp_frame : Certified64 LmDom log1mexp LmEnds64 where
  fn := log1mexpFn64 Mathri.Exp.F64.Inst.p0NoFma.fn Mathri.Expm1.F64.P0.Gen.noFma.fn
    Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.fn Mathri.Log.F64.Inst.p0NoFma.fn "mathri_log1mexp_p3" true
  p := 3
  theorem_ := "Mathri.Special.Exprel.F64.Inst.log1mexp_frame"
  sound := by
    rw [log1mexpFn64_run (wide := true)]
    exact lmD_spec Mathri.Exp.F64.Inst.p0NoFma.sound Mathri.Expm1.F64.P0.Gen.noFma.sound
      Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound Mathri.Log.F64.Inst.p0NoFma.sound

end Mathri.Special.Exprel.F64.Inst
