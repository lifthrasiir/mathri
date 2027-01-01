/-
What the programs of the directed modes of the binary64 `exp10m1` share, with FMA (`Exp10m1.F64.AnyMode.WideInst`) and
without (`Exp10m1.F64.AnyMode.NoFma.Inst`): the promise as a predicate of the function, and the value as `e^(x·log 10) - 1`.
-/
module

public import Mathri.Exp10m1.F64.AnyMode.Ker
public import Mathri.Exp10m1.Promise

@[expose] public section

namespace Mathri.Exp10m1.F64.AnyMode.Inst

open Mathri.Exp10m1 Mathri.F64 FloatLib.Floats

/-- The promise of `mathri_exp10m1_<acc>`, of the function a program computes. -/
def on64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Exp10m1Spec64CR g
  | .p n => Exp10m1Spec64 g n

theorem value_eq (t : ℝ) : Real.exp (t * Real.log 10) - 1 = e10m1 t := by
  unfold e10m1
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num)]

end Mathri.Exp10m1.F64.AnyMode.Inst
