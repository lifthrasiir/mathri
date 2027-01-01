/-
What the programs of the directed modes of the binary64 `exp2m1` share, with FMA (`Exp2m1.F64.AnyMode.WideInst`) and
without (`Exp2m1.F64.AnyMode.NoFma.Inst`): the promise as a predicate of the function, and the value as `e^(x·log 2) - 1`.
-/
module

public import Mathri.Exp2m1.F64.AnyMode.Ker
public import Mathri.Exp2m1.Promise

@[expose] public section

namespace Mathri.Exp2m1.F64.AnyMode.Inst

open Mathri.Exp2m1 Mathri.F64 FloatLib.Floats

/-- The promise of `mathri_exp2m1_<acc>`, of the function a program computes. -/
def on64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Exp2m1Spec64CR g
  | .p n => Exp2m1Spec64 g n

theorem value_eq (t : ℝ) : Real.exp (t * Real.log 2) - 1 = (2 : ℝ) ^ t - 1 := by
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num)]

end Mathri.Exp2m1.F64.AnyMode.Inst
