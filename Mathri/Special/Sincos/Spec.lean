/-
What `sincos` and `sincosf` promise: the first result is a `sin` and the second a `cos`, each within `2^p`
units in the last place of the true value, or each correctly rounded, as the functions of one result (`Mathri.Sin`,
`Mathri.Cos`). The correctly rounded ones are so in every rounding mode (`Spec64CRM`, `Spec32CRM`).
-/
module

public import Mathri.Sin.F64.P0.SinCosSpec
public import Mathri.Sin.F32.CR.CellPoly.Spec
public import Mathri.F64.Directed
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.Sincos

open FloatLib.Floats

/-- The binary64 `sincos`: `(sin x, cos x)`. -/
abbrev Spec64 := Sin.SinCosSpec64

/-- The binary32 `sincos`: `(sin x, cos x)`. -/
def Spec32 (f : Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  Sin.SinSpecFull (fun x => (f x).1) p ∧ Cos.CosSpecFull (fun x => (f x).2) p

/-- A faithful binary64 `sincos`. -/
abbrev Certified64 := Sin.CertifiedSinCos64

/-- A faithful binary32 `sincos`. -/
structure Certified32 where
  fn : IR.Fn1I
  theorem_ : String
  sound : Spec32 fn.run 0

/-! ## Correctly rounded -/

/-- The correctly rounded binary64 `sincos`. -/
def Spec64CR (f : Binary64 → Binary64 × Binary64) : Prop :=
  Sin.SinSpec64CR (fun x => (f x).1) ∧ Cos.CosSpec64CR (fun x => (f x).2)

/-- The correctly rounded binary32 `sincos`. -/
def Spec32CR (f : Binary32 → Binary32 × Binary32) : Prop :=
  Sin.SinSpecCR (fun x => (f x).1) ∧ Cos.CosSpecCR (fun x => (f x).2)

/-- The binary64 `(sin x, cos x)` rounded in the directed mode `m`. -/
def Spec64Dir (m : IR.Mode) (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → F64.IsRound m (Real.sin (F64.val x)) (f x).1) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.IsRound m (Real.cos (F64.val x)) (f x).2) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → (f x).1 = x)

/-- What the correctly rounded binary64 `sincos` promises of its run in the mode `m`: the rounding in `m`, to
nearest, down, up or toward zero. -/
def Spec64CRM (m : IR.Mode) (f : Binary64 → Binary64 × Binary64) : Prop :=
  (m = .nearest → Spec64CR f) ∧ (m = .down ∨ m = .up ∨ m = .towardZero → Spec64Dir m f)

/-- The same of the binary32 `sincosf`. -/
def Spec32CRM (m : IR.Mode) (f : Binary32 → Binary32 × Binary32) : Prop :=
  (m = .nearest → Spec32CR f) ∧ (m = .down ∨ m = .up ∨ m = .towardZero →
    Sin.SinSpec32RM m (fun x => (f x).1) ∧ Sin.CosSpec32RM m (fun x => (f x).2))

end Mathri.Special.Sincos
