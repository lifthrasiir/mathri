/-
What the binary64 interval versions `sinpi_in`, `cospi_in` and `tanpi_in` promise
(`PiSpec64In`), as the binary32 ones (`Mathri.Pi.SinPiSpec32In`): a strict enclosure
(`Mathri.F64.EnclX`) off the special points, the IEEE value of the correctly rounded function
as both ends at them, `[NaN, NaN]` for NaN and the infinities.
-/
module

public import Mathri.Pi.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Pi

open FloatLib.Floats Formats.BinaryInterchange

/-- The interval version of a binary64 `sinpi`: a strict enclosure (`Mathri.F64.EnclX`) off the
integers, `[r, r]` at an integer with `r` the IEEE zero of `SinPiSpec64`, `[NaN, NaN]` for NaN and
the infinities. -/
def SinPiSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, F64.val x ≠ n) →
    F64.EnclX (f x).1 (f x).2 (Real.sin (Real.pi * F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n →
    ExecFloat.Binary.toNatBits (f x).1 = zeroOf64 x ∧ ExecFloat.Binary.toNatBits (f x).2 = zeroOf64 x) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of a binary64 `cospi`, as `SinPiSpec64In`: `[+0, +0]` at the
half-integers. -/
def CosPiSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, F64.val x ≠ n + 1 / 2) →
    F64.EnclX (f x).1 (f x).2 (Real.cos (Real.pi * F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x).1 = 0 ∧ ExecFloat.Binary.toNatBits (f x).2 = 0) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of a binary64 `tanpi`, as `SinPiSpec64In`: `[r, r]` at the zeros and
poles, with `r` the IEEE value of `TanPiSpec64`. -/
def TanPiSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, 2 * F64.val x ≠ n) →
    F64.EnclX (f x).1 (f x).2 (Real.tan (Real.pi * F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n →
    ExecFloat.Binary.toNatBits (f x).1 =
        (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits (f x).2 =
        (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x).1 = 0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits (f x).2 = 0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `fn` in binary64. -/
def PiSpec64In : PiFn → (Binary64 → Binary64 × Binary64) → Prop
  | .sin => SinPiSpec64In
  | .cos => CosPiSpec64In
  | .tan => TanPiSpec64In

/-- A binary64 MathriIR interval function together with its promise. -/
structure CertifiedPi64In where
  which : PiFn
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  axiom_ : String
  sound : PiSpec64In which fn.run

end Mathri.Pi
