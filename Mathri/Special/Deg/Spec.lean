/-
What `sind`, `cosd` and `tand` promise: `sin`, `cos` and `tan` of an angle of `x` degrees,
`πx/180` radians, for every finite `x`, with the zeros and poles as `sinpi`, `cospi` and `tanpi` of
`x/180` have them (IEEE 754-2019, 9.2.1):

* `sind(180n)` is a zero with the sign of `x`;
* `cosd(180n + 90) = +0` for every integer `n`;
* `tand(+180n) = +0` for even and `-0` for odd integers `n ≥ 0`, and `tand(-180n) = -tand(180n)`;
* `tand(180n + 90) = +∞` for even and `-∞` for odd integers `n`;
* NaN for NaN and infinities.

Everywhere else the result is within `2^p` ulp of the exact value (`p = some p`), or the exact value
correctly rounded to nearest-even (`p = none`), which gives the exact value where it is rational:
`sind(30) = 0.5`, `tand(45) = 1`. The types `PiFn` (which function) and `Acc32` are those of
`Mathri.Pi.Spec`.
-/
module

public import Mathri.Pi.Spec

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.Pi FloatLib.Floats Formats.BinaryInterchange

/-- The promise of a binary32 `sind`. -/
def SinDSpec32 (f : Binary32 → Binary32) (p : Option ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ 180 * n) →
    Acc32 p (f x) (Real.sin (Real.pi * (F32.val x / 180)))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n →
    ExecFloat.Binary.toNatBits (f x) = zeroOf32 x) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary32 `cosd`. -/
def CosDSpec32 (f : Binary32 → Binary32) (p : Option ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ 180 * n + 90) →
    Acc32 p (f x) (Real.cos (Real.pi * (F32.val x / 180)))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n + 90 →
    ExecFloat.Binary.toNatBits (f x) = 0) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary32 `tand`. -/
def TanDSpec32 (f : Binary32 → Binary32) (p : Option ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ 90 * n) →
    Acc32 p (f x) (Real.tan (Real.pi * (F32.val x / 180)))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n →
    ExecFloat.Binary.toNatBits (f x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n + 90 →
    ExecFloat.Binary.toNatBits (f x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of `fn` of degrees in binary32. -/
def DegSpec32 : PiFn → (Binary32 → Binary32) → Option ℤ → Prop
  | .sin => SinDSpec32
  | .cos => CosDSpec32
  | .tan => TanDSpec32

/-- The interval version of `sind`: a strict enclosure (`Mathri.F32.EnclX`) off the multiples of
180, `[r, r]` there with `r` the zero of `SinDSpec32`, `[NaN, NaN]` for NaN and the infinities. -/
def SinDSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ 180 * n) →
    F32.EnclX (f x).1 (f x).2 (Real.sin (Real.pi * (F32.val x / 180)))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n →
    ExecFloat.Binary.toNatBits (f x).1 = zeroOf32 x ∧ ExecFloat.Binary.toNatBits (f x).2 = zeroOf32 x) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `cosd`, as `SinDSpec32In`: `[+0, +0]` at `180n + 90`. -/
def CosDSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ 180 * n + 90) →
    F32.EnclX (f x).1 (f x).2 (Real.cos (Real.pi * (F32.val x / 180)))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n + 90 →
    ExecFloat.Binary.toNatBits (f x).1 = 0 ∧ ExecFloat.Binary.toNatBits (f x).2 = 0) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `tand`, as `SinDSpec32In`: `[r, r]` at the zeros and poles, with `r` the
value of `TanDSpec32`. -/
def TanDSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ 90 * n) →
    F32.EnclX (f x).1 (f x).2 (Real.tan (Real.pi * (F32.val x / 180)))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n →
    ExecFloat.Binary.toNatBits (f x).1 =
        (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits (f x).2 =
        (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = 180 * n + 90 →
    ExecFloat.Binary.toNatBits (f x).1 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits (f x).2 = 0x7f800000 + n.natAbs % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `fn` of degrees in binary32. -/
def DegSpec32In : PiFn → (Binary32 → Binary32 × Binary32) → Prop
  | .sin => SinDSpec32In
  | .cos => CosDSpec32In
  | .tan => TanDSpec32In

/-- A binary32 MathriIR interval function together with its promise. -/
structure CertifiedDeg32In where
  which : PiFn
  fn : Mathri.IR.Fn1I
  theorem_ : String
  axiom_ : String
  sound : DegSpec32In which fn.run

/-- A binary32 MathriIR function together with its promise: the only thing the C printer accepts. -/
structure CertifiedDeg32 where
  which : PiFn
  fn : Mathri.IR.Fn1
  /-- `none` for correct rounding, `some p` for `2^p` ulp. -/
  p : Option ℤ
  /-- The name of the Lean theorem, and of the axiom it rests on, for the C header. -/
  theorem_ : String
  axiom_ : Option String := none
  sound : DegSpec32 which fn.run p

/-! ## binary64 -/

/-- The promise of a binary64 `sind`. -/
def SinDSpec64 (f : Binary64 → Binary64) (p : Option ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, F64.val x ≠ 180 * n) →
    Acc64 p (f x) (Real.sin (Real.pi * (F64.val x / 180)))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = 180 * n →
    ExecFloat.Binary.toNatBits (f x) = zeroOf64 x) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary64 `cosd`. -/
def CosDSpec64 (f : Binary64 → Binary64) (p : Option ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, F64.val x ≠ 180 * n + 90) →
    Acc64 p (f x) (Real.cos (Real.pi * (F64.val x / 180)))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = 180 * n + 90 →
    ExecFloat.Binary.toNatBits (f x) = 0) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary64 `tand`. -/
def TanDSpec64 (f : Binary64 → Binary64) (p : Option ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, F64.val x ≠ 90 * n) →
    Acc64 p (f x) (Real.tan (Real.pi * (F64.val x / 180)))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = 180 * n →
    ExecFloat.Binary.toNatBits (f x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = 180 * n + 90 →
    ExecFloat.Binary.toNatBits (f x) = 0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of `fn` of degrees in binary64. -/
def DegSpec64 : PiFn → (Binary64 → Binary64) → Option ℤ → Prop
  | .sin => SinDSpec64
  | .cos => CosDSpec64
  | .tan => TanDSpec64

/-- A binary64 MathriIR function together with its promise. -/
structure CertifiedDeg64 where
  which : PiFn
  fn : Mathri.IR.Fn1D
  p : Option ℤ
  theorem_ : String
  sound : DegSpec64 which fn.run p

end Mathri.Special.Deg
