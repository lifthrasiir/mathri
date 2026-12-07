/-
The promises of the base-2 exponential functions.

Unlike `sin`, `2^x` leaves the finite range: every finite `x` at or above the format's maximum
exponent plus one (`128` for binary32) overflows, and the functions return `+∞` there, as `RN`
does under IEEE 754. Below, `RN(2^x)` is finite and the functions return it (or a value within the
stated ulps of `2^x`); it is `+0` from the format's tie point down (`2^-150 = (0 + 2^-149)/2` for
binary32, which rounds to the even `+0`), and the functions return `+0` there. NaN gives NaN,
`+∞` gives `+∞` and `-∞` gives `+0`, as in ISO C.
-/
import Mathri.F32.Ops
import Mathri.IR

namespace Mathri.Exp2

open Mathri.F32 FloatLib.Floats

/-- `+∞` in binary32. -/
def inf32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7f800000

/-- `-∞` in binary32. -/
def ninf32 : Binary32 := ExecFloat.Binary.ofNatBits 0xff800000

/-- `+0` in binary32. -/
def zero32 : Binary32 := ExecFloat.Binary.ofNatBits 0

/-- The special inputs and the ends of the range, common to every binary32 promise. -/
def Exp2SpecEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 128 ≤ val x → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x ≤ -150 → f x = zero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = zero32

/-- Within `2^p` binary32 ulp of `2^x` on every finite input below `128`, and the ends. -/
def Exp2Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 →
    Fin32 (f x) ∧ |val (f x) - (2 : ℝ) ^ val x| ≤ 2 ^ p * ulp ((2 : ℝ) ^ val x)) ∧
  Exp2SpecEnds32 f

/-- A binary32 MathriIR function together with its `Exp2Spec32`. -/
structure CertifiedExp2f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Exp2Spec32 fn.run p

/-- Correct rounding: `RN(2^x)` on every finite input below `128`, and the ends. -/
def Exp2Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt ((2 : ℝ) ^ val x)) ∧
  Exp2SpecEnds32 f

/-- A binary32 MathriIR function together with its `Exp2Spec32CR`. -/
structure CertifiedExp2fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Exp2Spec32CR fn.run

end Mathri.Exp2
