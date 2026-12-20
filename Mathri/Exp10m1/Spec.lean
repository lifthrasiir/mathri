/-
The promises of `exp10m1(x) = 10^x - 1` (ISO C23).

`10^x - 1` leaves the finite range above: where it is at least `2^128` (binary32), it lies above the
largest finite value and half its ulp, and the functions return `+∞` there, as `RN` does under
IEEE 754; no binary32 `x` has `10^x - 1` between the largest finite value and `2^128`. Below that,
the functions return `RN(10^x - 1)` (or a value within the stated ulps of it). The function is
bounded below by `-1`, which it never reaches on a finite input. NaN gives NaN, `+∞` gives `+∞`,
`-∞` gives `-1`, and `±0` give `±0`, as in ISO C (Annex F).

The binary64 `exp10m1` has the same promises, with `2^1024` for `2^128`.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64)

/-- The real function, `10^x - 1`. -/
noncomputable def e10m1 (x : ℝ) : ℝ := (10 : ℝ) ^ x - 1

/-- `-1` in binary32. -/
def mone32 : Binary32 := ExecFloat.Binary.ofNatBits 0xbf800000

/-- `-1` in binary64. -/
def mone64 : Binary64 := ExecFloat.Binary.ofNatBits 0xbff0000000000000

/-- Past the overflow threshold, on NaN, `±∞` and `±0`: common to every binary32 promise. -/
def Exp10m1Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 2 ^ 128 ≤ e10m1 (val x) → f x = inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = mone32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `10^x - 1` where it is below `2^128`, and the ends. -/
def Exp10m1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → e10m1 (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - e10m1 (val x)| ≤ 2 ^ p * ulp (e10m1 (val x))) ∧
  Exp10m1Ends32 f

/-- Correct rounding: `RN(10^x - 1)` where it is below `2^128`, and the ends. -/
def Exp10m1Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → e10m1 (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (e10m1 (val x))) ∧
  Exp10m1Ends32 f

/-- Correct rounding in the mode `m`: on every finite nonzero input the rounding of `10^x - 1` in
`m` (`F32.IsRound`, overflow included), and the ends that do not depend on the mode. -/
def Exp10m1Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (e10m1 (val x)) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = mone32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- A binary32 MathriIR function together with its `Exp10m1Spec32`. -/
structure CertifiedExp10m1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Exp10m1Spec32 fn.run p

/-- A binary32 MathriIR function together with its `Exp10m1Spec32CR`. -/
structure CertifiedExp10m1fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Exp10m1Spec32CR fn.run

/-- The binary32 interval version: on every finite `x`, `[lo, hi]` encloses `10^x - 1` with no
finite binary32 strictly between its ends (`F32.EnclX`: `lo = hi` exactly where `10^x - 1` is a
binary32, at `±0` and the integers `1 … 7`; `hi = +∞` from `0x1.344136p5` up); NaN gives NaN, `+∞`
gives `[+∞, +∞]`, `-∞` gives `[-1, -1]`. -/
def Exp10m1Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 ((10 : ℝ) ^ val x - 1)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (mone32, mone32)

/-- A binary32 MathriIR interval function together with its `Exp10m1Spec32In`. -/
structure CertifiedExp10m1fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Exp10m1Spec32In fn.run

/-! ## binary64 -/

/-- Past the overflow threshold, on NaN, `±∞` and `±0`: common to every binary64 promise. -/
def Exp10m1Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 2 ^ 1024 ≤ e10m1 (F64.val x) → f x = inf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f F64.ninf64 = mone64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `10^x - 1` where it is below `2^1024`, and the ends. -/
def Exp10m1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → e10m1 (F64.val x) < 2 ^ 1024 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - e10m1 (F64.val x)| ≤ 2 ^ p * F64.ulp (e10m1 (F64.val x))) ∧
  Exp10m1Ends64 f

/-- Correct rounding: `RN(10^x - 1)` where it is below `2^1024`, and the ends. -/
def Exp10m1Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → e10m1 (F64.val x) < 2 ^ 1024 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (e10m1 (F64.val x))) ∧
  Exp10m1Ends64 f

/-- A binary64 MathriIR function together with its `Exp10m1Spec64`. -/
structure CertifiedExp10m1 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Exp10m1Spec64 fn.run p

/-- A binary64 MathriIR function together with its `Exp10m1Spec64CR`. -/
structure CertifiedExp10m1CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Exp10m1Spec64CR fn.run

/-- The interval version: on every finite `x`, `[lo, hi]` encloses `10^x - 1` with no finite
binary64 strictly between its ends (`F64.EnclX`: `lo = hi` exactly at `x = ±0` and `x = 1 … 15`;
`hi = +∞` above the largest finite value); NaN gives NaN, `+∞` gives `[+∞, +∞]`, `-∞` gives
`[-1, -1]`. -/
def Exp10m1Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (e10m1 (F64.val x))) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧ f F64.ninf64 = (mone64, mone64)

/-- A binary64 MathriIR interval function together with its `Exp10m1Spec64In`. -/
structure CertifiedExp10m1In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Exp10m1Spec64In fn.run

end Mathri.Exp10m1
