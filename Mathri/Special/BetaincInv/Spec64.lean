/-
The promises of `betainc_reg_inv` and `betaincc_reg_inv` in binary64: as in binary32 (`Mathri.Special.BetaincInv.Spec`).
-/
module

public import Mathri.Special.BetaincInv.Spec
public import Mathri.Special.BetaincReg.Spec64

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos64 Zero64 Neg64)
open Mathri.Special.GammaInc (one64)

/-- The value for `p = 0` of the inverse of `I` (`c = false`) or of `1 - I` (`c = true`). -/
def at0D (c : Bool) : Binary64 := if c then one64 else F64.zero64

/-- The ends of `p`, and the arguments outside the domain (binary64). -/
def Ends64 (c : Bool) (f : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  (∀ a b p : Binary64, (¬ Pos64 a ∨ ¬ Pos64 b) → ExecFloat.Binary.isNaN (f a b p) = true) ∧
  (∀ a b p : Binary64, (ExecFloat.Binary.isNaN p = true ∨ Neg64 p ∨ p = F64.inf64 ∨ F64.Fin64 p ∧ 1 < F64.val p) →
    ExecFloat.Binary.isNaN (f a b p) = true) ∧
  (∀ a b p : Binary64, Pos64 a → Pos64 b → Zero64 p → f a b p = at0D c) ∧
  (∀ a b p : Binary64, Pos64 a → Pos64 b → p = one64 → f a b p = at0D (!c))

/-- Within `2^p` binary64 ulp of the `x` with `I_x(a, b) = q` or `1 - I_x(a, b) = q`, for finite `a, b > 0` and `0 < q < 1`; and the ends. -/
def Spec64 (c : Bool) (f : Binary64 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ a b q : Binary64, Pos64 a → Pos64 b → Pos64 q → F64.val q < 1 →
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (∀ y : ℝ, 0 < y → y < 1 → (tailR c (F64.val a) (F64.val b) y = F64.val q ↔ y = x)) ∧ F64.Close64 (f a b q) x p) ∧
  Ends64 c f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 (c : Bool) where
  fn : Mathri.IR.Fn3D
  p : ℤ
  theorem_ : String
  sound : Spec64 c fn.run p

end Mathri.Special.BetaincInv
