/-
The promises of `gamma_p_inv` and `gamma_q_inv` in binary64: as in binary32 (`Mathri.Special.GammaIncInv.Spec`), the values at the ends included.
-/
module

public import Mathri.Special.GammaInc.Spec64

@[expose] public section

namespace Mathri.Special.GammaIncInv

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos64 Zero64 Neg64)
open Mathri.Special.GammaInc (pqR one64)

/-- Where the inverse of `P` (`c = false`) or `Q` (`c = true`) is 0, and where it is `+∞` (binary64). -/
def at0D (c : Bool) : Binary64 := if c then F64.inf64 else F64.zero64
def at1D (c : Bool) : Binary64 := if c then F64.zero64 else F64.inf64

/-- The ends of `p`, and the arguments outside the domain (binary64). -/
def Ends64 (c : Bool) (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ a p : Binary64, ¬ Pos64 a → ExecFloat.Binary.isNaN (f a p) = true) ∧
  (∀ a p : Binary64, (ExecFloat.Binary.isNaN p = true ∨ Neg64 p ∨ p = F64.inf64 ∨ F64.Fin64 p ∧ 1 < F64.val p) →
    ExecFloat.Binary.isNaN (f a p) = true) ∧
  (∀ a p : Binary64, Pos64 a → Zero64 p → f a p = at0D c) ∧
  (∀ a p : Binary64, Pos64 a → p = one64 → f a p = at1D c)

/-- Within `2^p` binary64 ulp of the `x > 0` with `P(a, x) = q` or `Q(a, x) = q`, for finite `a > 0` and `0 < q < 1`; and the ends. -/
def Spec64 (c : Bool) (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ a q : Binary64, Pos64 a → Pos64 q → F64.val q < 1 →
    ∃ x : ℝ, 0 < x ∧ (∀ y : ℝ, 0 < y → (pqR c (F64.val a) y = F64.val q ↔ y = x)) ∧ F64.Close64 (f a q) x p) ∧
  Ends64 c f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 (c : Bool) where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Spec64 c fn.run p

end Mathri.Special.GammaIncInv
