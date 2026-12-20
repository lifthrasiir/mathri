/-
The promises of the functions `2^x - 1` (`exp2m1f`, `exp2m1`; ISO C23, Annex F.10.3.4).

`2^x - 1` leaves the finite range above: every finite `x` at or above the format's maximum
exponent plus one (`128` for binary32, `1024` for binary64) overflows, and the functions return
`+∞` there, as `RN` does under IEEE 754. Below, `RN(2^x - 1)` is finite and lies in `[-1, ∞)`;
the functions return it (or a value within the stated ulps of `2^x - 1`). Annex F's special
values: `±0` give `±0`, `-∞` gives `-1`, `+∞` gives `+∞`, NaN gives NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.F64.Directed
public import Mathri.F32.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64 ninf64 zero64)

/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- `-1` in binary32. -/
def none32 : Binary32 := ExecFloat.Binary.ofNatBits 0xbf800000

/-- `-0` in binary64. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- `-1` in binary64. -/
def none64 : Binary64 := ExecFloat.Binary.ofNatBits 0xbff0000000000000

/-- The special inputs and the end of the range, common to every binary32 promise. -/
def Exp2m1SpecEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 128 ≤ val x → f x = inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = none32 ∧ f zero32 = zero32 ∧ f nzero32 = nzero32

/-- Within `2^p` binary32 ulp of `2^x - 1` on every finite input below `128`, and the ends. -/
def Exp2m1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 →
    Fin32 (f x) ∧ |val (f x) - ((2 : ℝ) ^ val x - 1)| ≤ 2 ^ p * ulp ((2 : ℝ) ^ val x - 1)) ∧
  Exp2m1SpecEnds32 f

/-- A binary32 MathriIR function together with its `Exp2m1Spec32`. -/
structure CertifiedExp2m1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Exp2m1Spec32 fn.run p

/-- Correct rounding: `RN(2^x - 1)` on every finite input below `128`, and the ends. -/
def Exp2m1Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 →
    Fin32 (f x) ∧
      val (f x) = Formats.BinaryInterchange.Model.roundAt fmt ((2 : ℝ) ^ val x - 1)) ∧
  Exp2m1SpecEnds32 f

/-- A binary32 MathriIR function together with its `Exp2m1Spec32CR`. -/
structure CertifiedExp2m1fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Exp2m1Spec32CR fn.run

/-- The binary32 interval version: on every finite `x`, `[lo, hi]` encloses `2^x - 1` with no
finite binary32 strictly between its ends (`F32.EnclX`: `lo = hi` exactly where `2^x - 1` is a
binary32, at `±0` and the integers from `-24` to `24`; `hi = +∞` from `128` up); NaN gives NaN, `+∞`
gives `[+∞, +∞]`, `-∞` gives `[-1, -1]`. -/
def Exp2m1Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 ((2 : ℝ) ^ val x - 1)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (none32, none32)

/-- A binary32 MathriIR interval function together with its `Exp2m1Spec32In`. -/
structure CertifiedExp2m1fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Exp2m1Spec32In fn.run

/-! ## binary64 -/

/-- The special inputs and the end of the range, common to every binary64 promise. -/
def Exp2m1SpecEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1024 ≤ F64.val x → f x = inf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = none64 ∧ f zero64 = zero64 ∧ f nzero64 = nzero64

/-- Within `2^p` binary64 ulp of `2^x - 1` on every finite input below `1024`, and the ends. -/
def Exp2m1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - ((2 : ℝ) ^ F64.val x - 1)| ≤ 2 ^ p * F64.ulp ((2 : ℝ) ^ F64.val x - 1)) ∧
  Exp2m1SpecEnds64 f

/-- A binary64 MathriIR function together with its `Exp2m1Spec64`. -/
structure CertifiedExp2m1 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Exp2m1Spec64 fn.run p

/-- Correct rounding: `RN(2^x - 1)` on every finite input below `1024`, and the ends. -/
def Exp2m1Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt ((2 : ℝ) ^ F64.val x - 1)) ∧
  Exp2m1SpecEnds64 f

/-- A binary64 MathriIR function together with its `Exp2m1Spec64CR`. -/
structure CertifiedExp2m1CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Exp2m1Spec64CR fn.run

/-- The interval version: on every finite `x`, `[lo, hi]` encloses `2^x - 1` with no finite binary64
strictly between its ends (`F64.EnclX`: `lo = hi` exactly where `2^x - 1` is a binary64, at `±0`
and at the integers from `-53` to `53`; `hi = +∞` from `1024` up); NaN gives NaN, `+∞` gives
`[+∞, +∞]`, `-∞` gives `[-1, -1]`. -/
def Exp2m1Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 ((2 : ℝ) ^ F64.val x - 1)) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧ f ninf64 = (none64, none64)

/-- A binary64 MathriIR interval function together with its `Exp2m1Spec64In`. -/
structure CertifiedExp2m1In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Exp2m1Spec64In fn.run

end Mathri.Exp2m1
