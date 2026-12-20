/-
The promises of `expm1`, `e^x - 1` (C23 7.12.6.4, Annex F.10.3.4).

`e^x - 1` leaves the finite range where `e^x` does: from `x ≥ 128·log 2` (binary32) on,
`e^x - 1 ≥ 2^128` lies above the largest finite value and half its ulp, and the functions return
`+∞` there, as `RN` does under IEEE 754 (no binary32 `x` has `e^x` within `1` of `2^128`). Below,
they return `RN(e^x - 1)` (or a value within the stated ulps of it); `e^x - 1 > -1` everywhere,
and the binary32 results approach `-1` from about `x < -17.3`. NaN gives NaN, `+∞` gives `+∞`,
`-∞` gives `-1` (F.10.3.4), and `±0` give `±0`. For binary64 the end is `1024·log 2`.

The end is irrational, and no binary32 or binary64 lies on it; the programs test `x` against the
nearest values of the format.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F64.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Expm1

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64 ninf64)

/-- `-1` in binary32. -/
def mone32 : Binary32 := ExecFloat.Binary.ofNatBits 0xbf800000

/-- `-1` in binary64. -/
def mone64 : Binary64 := ExecFloat.Binary.ofNatBits 0xbff0000000000000

/-- The special inputs and the end of the range, common to every binary32 promise: `+∞` from
`128·log 2` up, NaN for NaN, `+∞` for `+∞`, `-1` for `-∞`, and `±0` for `±0`. -/
def Expm1Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 128 * Real.log 2 ≤ val x → f x = inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = mone32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `e^x - 1` on every finite input below `128·log 2`, and the
ends. -/
def Expm1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 * Real.log 2 →
    Fin32 (f x) ∧
      |val (f x) - (Real.exp (val x) - 1)| ≤ 2 ^ p * ulp (Real.exp (val x) - 1)) ∧
  Expm1Ends32 f

/-- A binary32 MathriIR function together with its `Expm1Spec32`. -/
structure CertifiedExpm1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Expm1Spec32 fn.run p

/-- Correct rounding: `RN(e^x - 1)` on every finite input below `128·log 2`, and the ends. -/
def Expm1Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 * Real.log 2 →
    Fin32 (f x) ∧
      val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.exp (val x) - 1)) ∧
  Expm1Ends32 f

/-- A binary32 MathriIR function together with its `Expm1Spec32CR`. -/
structure CertifiedExpm1fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Expm1Spec32CR fn.run

/-- What a binary32 program correctly rounded in the mode `m` promises: on every finite `x ≠ 0`
the rounding of `e^x - 1` in `m` (`F32.IsRound`: overflow included), and the special inputs. -/
def Expm1Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (Real.exp (val x) - 1) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = mone32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- The binary32 interval version: on every finite `x`, `[lo, hi]` encloses `e^x - 1` with no
finite binary32 strictly between its ends (`F32.EnclX`: `lo = hi` exactly at `±0`, the only binary32
input where `e^x - 1` is a binary32; `hi = +∞` from `0x1.62e43p6` up); NaN gives NaN, `+∞` gives
`[+∞, +∞]`, `-∞` gives `[-1, -1]`. -/
def Expm1Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.exp (val x) - 1)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (mone32, mone32)

/-- A binary32 MathriIR interval function together with its `Expm1Spec32In`. -/
structure CertifiedExpm1fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Expm1Spec32In fn.run

/-! ## binary64 -/

/-- The special inputs and the end of the range, common to every binary64 promise. -/
def Expm1Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1024 * Real.log 2 ≤ F64.val x → f x = inf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = mone64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `e^x - 1` on every finite input below `1024·log 2`, and the
ends. -/
def Expm1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - (Real.exp (F64.val x) - 1)| ≤
        2 ^ p * F64.ulp (Real.exp (F64.val x) - 1)) ∧
  Expm1Ends64 f

/-- A binary64 MathriIR function together with its `Expm1Spec64`. -/
structure CertifiedExpm1 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Expm1Spec64 fn.run p

/-- Correct rounding: `RN(e^x - 1)` on every finite input below `1024·log 2`, and the ends. -/
def Expm1Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧
      F64.val (f x) =
        Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.exp (F64.val x) - 1)) ∧
  Expm1Ends64 f

/-- A binary64 MathriIR function together with its `Expm1Spec64CR`. -/
structure CertifiedExpm1CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Expm1Spec64CR fn.run

/-- The interval version: on every finite `x`, `[lo, hi]` encloses `e^x - 1` with no finite binary64
strictly between its ends (`F64.EnclX`: `lo = hi` exactly at `x = ±0`; `hi = +∞` above the largest
finite value); NaN gives NaN, `+∞` gives `[+∞, +∞]`, `-∞` gives `[-1, -1]`. -/
def Expm1Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.exp (F64.val x) - 1)) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧ f ninf64 = (mone64, mone64)

/-- A binary64 MathriIR interval function together with its `Expm1Spec64In`. -/
structure CertifiedExpm1In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Expm1Spec64In fn.run

end Mathri.Expm1
