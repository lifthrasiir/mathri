/-
What `sinpi`, `cospi` and `tanpi` promise (IEEE 754-2019, 9.2 and 9.2.1): `sinPi(x) = sin(πx)`,
`cosPi(x) = cos(πx)`, `tanPi(x) = tan(πx)`, with

* `sinPi(+n) = +0` and `sinPi(-n) = -0` for integers `n ≥ 0` (a zero with the sign of `x`);
* `cosPi(n + ½) = +0` for every integer `n`;
* `tanPi(+n) = +0` for even and `-0` for odd integers `n ≥ 0`, and `tanPi(-n) = -tanPi(n)`;
* `tanPi(n + ½) = +∞` for even and `-∞` for odd integers `n`;
* NaN for NaN and infinities.

Everywhere else the result is within `2^p` ulp of the exact value (`p = some p`), or the exact
value correctly rounded to nearest-even (`p = none`). Words are compared as `toNatBits`: the sign
of a zero is part of the promise.
-/
module

public import Mathri.Sin.Spec

@[expose] public section

namespace Mathri.Pi

open FloatLib.Floats Formats.BinaryInterchange

/-! ## binary32 -/

/-- A binary32 result against the exact value `v`: finite, and `RN(v)` (`p = none`) or within
`2^p` ulp of `v`. -/
def Acc32 (p : Option ℤ) (y : Binary32) (v : ℝ) : Prop :=
  F32.Fin32 y ∧ match p with
    | none => F32.val y = Model.roundAt F32.fmt v
    | some p => |F32.val y - v| ≤ 2 ^ p * F32.ulp v

/-- The word of a zero with the sign of `x`. -/
def zeroOf32 (x : Binary32) : Nat := ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31

/-- The promise of a binary32 `sinpi`. -/
def SinPiSpec32 (f : Binary32 → Binary32) (p : Option ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n) →
    Acc32 p (f x) (Real.sin (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x) = zeroOf32 x) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary32 `cospi`. -/
def CosPiSpec32 (f : Binary32 → Binary32) (p : Option ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n + 1 / 2) →
    Acc32 p (f x) (Real.cos (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = 0) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary32 `tanpi`. -/
def TanPiSpec32 (f : Binary32 → Binary32) (p : Option ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, 2 * F32.val x ≠ n) →
    Acc32 p (f x) (Real.tan (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The interval version of `sinpi`: a strict enclosure (`Mathri.F32.EnclX`) off the integers,
`[r, r]` at an integer with `r` the IEEE zero of `SinPiSpec32`, `[NaN, NaN]` for NaN and the
infinities. -/
def SinPiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n) →
    F32.EnclX (f x).1 (f x).2 (Real.sin (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x).1 = zeroOf32 x ∧ ExecFloat.Binary.toNatBits (f x).2 = zeroOf32 x) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `cospi`, as `SinPiSpec32In`: `[+0, +0]` at the half-integers. -/
def CosPiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n + 1 / 2) →
    F32.EnclX (f x).1 (f x).2 (Real.cos (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x).1 = 0 ∧ ExecFloat.Binary.toNatBits (f x).2 = 0) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `tanpi`, as `SinPiSpec32In`: `[r, r]` at the zeros and poles, with `r`
the IEEE value of `TanPiSpec32`. -/
def TanPiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, 2 * F32.val x ≠ n) →
    F32.EnclX (f x).1 (f x).2 (Real.tan (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x).1 =
        (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits (f x).2 =
        (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x).1 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits (f x).2 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- Which of the three functions. -/
inductive PiFn where
  | sin
  | cos
  | tan
  deriving DecidableEq, Repr

/-- The promise of `fn` in binary32. -/
def PiSpec32 : PiFn → (Binary32 → Binary32) → Option ℤ → Prop
  | .sin => SinPiSpec32
  | .cos => CosPiSpec32
  | .tan => TanPiSpec32

/-- The interval version of `fn` in binary32. -/
def PiSpec32In : PiFn → (Binary32 → Binary32 × Binary32) → Prop
  | .sin => SinPiSpec32In
  | .cos => CosPiSpec32In
  | .tan => TanPiSpec32In

/-- A binary32 MathriIR interval function together with its promise. -/
structure CertifiedPi32In where
  which : PiFn
  fn : Mathri.IR.Fn1I
  theorem_ : String
  axiom_ : String
  sound : PiSpec32In which fn.run

/-- A binary32 MathriIR function together with its promise: the only thing the C printer accepts. -/
structure CertifiedPi32 where
  which : PiFn
  fn : Mathri.IR.Fn1
  /-- `none` for correct rounding, `some p` for `2^p` ulp. -/
  p : Option ℤ
  /-- The name of the Lean theorem, and of the axiom it rests on, for the C header. -/
  theorem_ : String
  axiom_ : Option String := none
  sound : PiSpec32 which fn.run p

/-! ## binary64 -/

/-- A binary64 result against the exact value `v`. -/
def Acc64 (p : Option ℤ) (y : Binary64) (v : ℝ) : Prop :=
  F64.Fin64 y ∧ match p with
    | none => F64.val y = Model.roundAt F64.fmt v
    | some p => |F64.val y - v| ≤ 2 ^ p * F64.ulp v

/-- The word of a zero with the sign of `x`. -/
def zeroOf64 (x : Binary64) : Nat := ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63

/-- The promise of a binary64 `sinpi`. -/
def SinPiSpec64 (f : Binary64 → Binary64) (p : Option ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, F64.val x ≠ n) →
    Acc64 p (f x) (Real.sin (Real.pi * F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n →
    ExecFloat.Binary.toNatBits (f x) = zeroOf64 x) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary64 `cospi`. -/
def CosPiSpec64 (f : Binary64 → Binary64) (p : Option ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, F64.val x ≠ n + 1 / 2) →
    Acc64 p (f x) (Real.cos (Real.pi * F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = 0) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary64 `tanpi`. -/
def TanPiSpec64 (f : Binary64 → Binary64) (p : Option ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, 2 * F64.val x ≠ n) →
    Acc64 p (f x) (Real.tan (Real.pi * F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n →
    ExecFloat.Binary.toNatBits (f x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = 0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of `fn` in binary64. -/
def PiSpec64 : PiFn → (Binary64 → Binary64) → Option ℤ → Prop
  | .sin => SinPiSpec64
  | .cos => CosPiSpec64
  | .tan => TanPiSpec64

/-- A binary64 MathriIR function together with its promise. -/
structure CertifiedPi64 where
  which : PiFn
  fn : Mathri.IR.Fn1D
  p : Option ℤ
  theorem_ : String
  axiom_ : Option String := none
  sound : PiSpec64 which fn.run p

end Mathri.Pi
