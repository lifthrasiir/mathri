/-
What the binary64 interval versions `sinh_in`, `cosh_in` and `tanh_in` promise, as the binary32
ones (`Mathri.Sinh.SinhSpec32In`, …): a strict enclosure (`Mathri.F64.EnclX`) of `f(x)` on every
finite `x` (`[largest finite, +∞]` past the overflow threshold, negated and swapped for the negative
ones), the IEEE value at the infinities and the signed zeros, `[NaN, NaN]` for NaN.
-/
module

public import Mathri.Sinh.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Sinh

open FloatLib.Floats Formats.BinaryInterchange

/-- The interval version of a binary64 `sinh`: on every finite input a strict enclosure of
`sinh x`, `[x, x]` at the signed zeros and at `±∞`, NaN for NaN. -/
def SinhSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.sinh (F64.val x))) ∧
  f F64.inf64 = (F64.inf64, F64.inf64) ∧ f F64.ninf64 = (F64.ninf64, F64.ninf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- The interval version of a binary64 `cosh`: on every finite input a strict enclosure of
`cosh x`, `[+∞, +∞]` at `±∞`, NaN for NaN. -/
def CoshSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.cosh (F64.val x))) ∧
  f F64.inf64 = (F64.inf64, F64.inf64) ∧ f F64.ninf64 = (F64.inf64, F64.inf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of a binary64 `tanh`: on every finite input a strict enclosure of
`tanh x`, `[x, x]` at the signed zeros, `[±1, ±1]` at `±∞`, NaN for NaN. -/
def TanhSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.tanh (F64.val x))) ∧
  f F64.inf64 = (one64, one64) ∧ f F64.ninf64 = (none64, none64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `SinhSpec64In`. -/
structure CertifiedSinhIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : SinhSpec64In fn.run

/-- A binary64 MathriIR interval function together with its `CoshSpec64In`. -/
structure CertifiedCoshIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : CoshSpec64In fn.run

/-- A binary64 MathriIR interval function together with its `TanhSpec64In`. -/
structure CertifiedTanhIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : TanhSpec64In fn.run

end Mathri.Sinh
