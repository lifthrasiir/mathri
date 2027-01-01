/-
The promise of the binary64 `expm1` as a predicate of the function, for the programs of its directed modes, with FMA
(`Expm1.F64.AnyMode.WideInst`) and without (`Expm1.F64.AnyMode.NoFma.Inst`).
-/
module

public import Mathri.Expm1.Promise

@[expose] public section

namespace Mathri.Expm1.F64.AnyMode.Inst

open Mathri.Expm1 Mathri.F64 FloatLib.Floats

/-- The promise of `mathri_expm1_<acc>`, of the function a program computes. -/
def emOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Expm1Spec64CR g
  | .p n => Expm1Spec64 g n

end Mathri.Expm1.F64.AnyMode.Inst
