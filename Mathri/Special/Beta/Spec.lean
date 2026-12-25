/-
The promises of `beta` in binary32.

`beta(a, b)` is `B(a, b) = Γ(a)Γ(b)/Γ(a + b)` for `a, b > 0`. It overflows to `+∞` where an argument is tiny
and underflows to subnormal values and `+0`. At the ends the limits: `+∞` at a zero of either sign with
a zero or a finite positive argument, `+0` at `+∞` with `+∞` or a finite positive argument. A negative argument,
`-∞`, a zero with `+∞`, and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathri.Pow.Spec
public import Mathri.Special.Beta.Real

@[expose] public section

namespace Mathri.Special.Beta

open FloatLib.Floats

/-- A finite positive number. -/
def Pos32 (x : Binary32) : Prop := F32.Fin32 x ∧ 0 < F32.val x
/-- `±0`. -/
def Zero32 (x : Binary32) : Prop := F32.Fin32 x ∧ F32.val x = 0
/-- A finite negative number, or `-∞`. -/
def Neg32 (x : Binary32) : Prop := x = F32.ninf32 ∨ (F32.Fin32 x ∧ F32.val x < 0)

/-- `beta` where an argument is not finite and positive (binary32). -/
def BetaEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ a b : Binary32, (ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN b = true ∨ Neg32 a ∨ Neg32 b) →
    ExecFloat.Binary.isNaN (f a b) = true) ∧
  (∀ a b : Binary32, (Zero32 a ∧ b = F32.inf32 ∨ a = F32.inf32 ∧ Zero32 b) →
    ExecFloat.Binary.isNaN (f a b) = true) ∧
  (∀ a b : Binary32, (Zero32 a ∧ (Zero32 b ∨ Pos32 b) ∨ Pos32 a ∧ Zero32 b) → f a b = F32.inf32) ∧
  (∀ a b : Binary32, (a = F32.inf32 ∧ (b = F32.inf32 ∨ Pos32 b) ∨ Pos32 a ∧ b = F32.inf32) →
    f a b = F32.zero32)

/-- Within `2^p` binary32 ulp of `B(a, b)` for finite positive `a` and `b`, or `+∞` where a value within `2^p`
ulp of it lies beyond the largest finite binary32 (`Mathri.Pow.Close32`), and the ends. -/
def BetaSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ a b : Binary32, Pos32 a → Pos32 b → Pow.Close32 (f a b) (betaR (F32.val a) (F32.val b)) p) ∧
  BetaEnds32 f

/-- A binary32 MathriIR function together with its `BetaSpec32`. -/
structure CertifiedBeta32 where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : BetaSpec32 fn.run p

end Mathri.Special.Beta
