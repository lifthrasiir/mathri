/-
The promises of the base-2 exponential functions.

Unlike `sin`, `2^x` leaves the finite range: every finite `x` at or above the format's maximum
exponent plus one (`128` for binary32) overflows, and the functions return `+∞` there, as `RN`
does under IEEE 754. Below, `RN(2^x)` is finite and the functions return it (or a value within the
stated ulps of `2^x`); it is `+0` from the format's tie point down (`2^-150 = (0 + 2^-149)/2` for
binary32, which rounds to the even `+0`), and the functions return `+0` there. NaN gives NaN,
`+∞` gives `+∞` and `-∞` gives `+0`, as in ISO C. For binary64 the ends are `1024` and
`-1075` (`2^-1075 = (0 + 2^-1074)/2`).
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
import Mathri.F32.Interval
public import Mathri.F32.Directed
public import Mathri.F64.EFT
public import Mathri.F64.Interval
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64 ninf64 zero64)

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

/-- The interval version: on every finite input a strict enclosure of `2^x` (`Mathri.F32.EnclX`:
the ends differ only when `2^x` is no binary32, so that they are its directed roundings), and at
the special inputs both ends are the result: NaN for NaN, `+∞` for `+∞`, `+0` for `-∞`. -/
def Exp2Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 ((2 : ℝ) ^ val x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (zero32, zero32)

/-- A binary32 MathriIR interval function together with its `Exp2Spec32In`. -/
structure CertifiedExp2fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Exp2Spec32In fn.run

/-! ## binary64 -/

/-- The special inputs and the ends of the range, common to every binary64 promise. -/
def Exp2SpecEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1024 ≤ F64.val x → f x = inf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≤ -1075 → f x = zero64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = zero64

/-- Within `2^p` binary64 ulp of `2^x` on every finite input below `1024`, and the ends. -/
def Exp2Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - (2 : ℝ) ^ F64.val x| ≤ 2 ^ p * F64.ulp ((2 : ℝ) ^ F64.val x)) ∧
  Exp2SpecEnds64 f

/-- A binary64 MathriIR function together with its `Exp2Spec64`. -/
structure CertifiedExp2 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Exp2Spec64 fn.run p

/-- Correct rounding: `RN(2^x)` on every finite input below `1024`, and the ends. -/
def Exp2Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt ((2 : ℝ) ^ F64.val x)) ∧
  Exp2SpecEnds64 f

/-- A binary64 MathriIR function together with its `Exp2Spec64CR`. -/
structure CertifiedExp2CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Exp2Spec64CR fn.run

/-- The binary64 interval version: on every finite input a strict enclosure of `2^x`
(`Mathri.F64.EnclX`: `[2^x, 2^x]` at the integers from `-1074` to `1023`, and `[+0, 2^-1074]` below
`2^-1074`), and at the special inputs both ends are the result: NaN for NaN, `+∞` for `+∞`, `+0` for
`-∞`. -/
def Exp2Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 ((2 : ℝ) ^ F64.val x)) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧ f ninf64 = (zero64, zero64)

/-- A binary64 MathriIR interval function together with its `Exp2Spec64In`. -/
structure CertifiedExp2In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Exp2Spec64In fn.run

end Mathri.Exp2
