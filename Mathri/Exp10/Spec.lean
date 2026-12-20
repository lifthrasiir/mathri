/-
The promises of the base-10 exponential functions.

`10^x` leaves the finite range: from `x ≥ 128·log10 2` (binary32) on, `10^x ≥ 2^128` lies above the
largest finite value and half its ulp, and the functions return `+∞` there, as `RN` does under
IEEE 754. Below, `RN(10^x)` is finite and the functions return it (or a value within the stated
ulps of `10^x`); from `x ≤ -150·log10 2` down, `10^x ≤ 2^-150 = (0 + 2^-149)/2` rounds to the even
`+0`, and the functions return `+0` there. NaN gives NaN, `+∞` gives `+∞` and `-∞` gives `+0`, as
in ISO C (C23 F.10.3.4). For binary64 the ends are `1024·log10 2` and `-1075·log10 2`.

The ends are irrational, and no binary32 or binary64 lies on them; the programs test `x` against the
nearest values of the format. `10^x` is exact at the integers `0 ≤ x ≤ 10` (binary32) and
`0 ≤ x ≤ 22` (binary64), where the correctly rounded programs return it with no flag.
-/
module

public import Mathri.Exp2.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Exp10

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64 ninf64 zero64)

/-- The special inputs and the ends of the range, common to every binary32 promise. -/
def Exp10SpecEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 128 * Real.log 2 ≤ val x * Real.log 10 → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x * Real.log 10 ≤ -150 * Real.log 2 → f x = zero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = zero32

/-- Within `2^p` binary32 ulp of `10^x` on every finite input below `128·log10 2`, and the ends. -/
def Exp10Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x * Real.log 10 < 128 * Real.log 2 →
    Fin32 (f x) ∧ |val (f x) - (10 : ℝ) ^ val x| ≤ 2 ^ p * ulp ((10 : ℝ) ^ val x)) ∧
  Exp10SpecEnds32 f

/-- A binary32 MathriIR function together with its `Exp10Spec32`. -/
structure CertifiedExp10f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Exp10Spec32 fn.run p

/-- Correct rounding: `RN(10^x)` on every finite input below `128·log10 2`, and the ends. -/
def Exp10Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x * Real.log 10 < 128 * Real.log 2 →
    Fin32 (f x) ∧
      val (f x) = Formats.BinaryInterchange.Model.roundAt fmt ((10 : ℝ) ^ val x)) ∧
  Exp10SpecEnds32 f

/-- A binary32 MathriIR function together with its `Exp10Spec32CR`. -/
structure CertifiedExp10fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Exp10Spec32CR fn.run

/-- The interval version: on every finite input a strict enclosure of `10^x` (`Mathri.F32.EnclX`:
the ends differ only when `10^x` is no binary32, so that they are its directed roundings), and at
the special inputs both ends are the result: NaN for NaN, `+∞` for `+∞`, `+0` for `-∞`. -/
def Exp10Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 ((10 : ℝ) ^ val x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (zero32, zero32)

/-- A binary32 MathriIR interval function together with its `Exp10Spec32In`. -/
structure CertifiedExp10fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Exp10Spec32In fn.run

/-! ## binary64 -/

/-- The special inputs and the ends of the range, common to every binary64 promise. -/
def Exp10SpecEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1024 * Real.log 2 ≤ F64.val x * Real.log 10 → f x = inf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x * Real.log 10 ≤ -1075 * Real.log 2 → f x = zero64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = zero64

/-- Within `2^p` binary64 ulp of `10^x` on every finite input below `1024·log10 2`, and the ends. -/
def Exp10Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x * Real.log 10 < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - (10 : ℝ) ^ F64.val x| ≤ 2 ^ p * F64.ulp ((10 : ℝ) ^ F64.val x)) ∧
  Exp10SpecEnds64 f

/-- A binary64 MathriIR function together with its `Exp10Spec64`. -/
structure CertifiedExp10 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Exp10Spec64 fn.run p

/-- Correct rounding: `RN(10^x)` on every finite input below `1024·log10 2`, and the ends. -/
def Exp10Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x * Real.log 10 < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt ((10 : ℝ) ^ F64.val x)) ∧
  Exp10SpecEnds64 f

/-- A binary64 MathriIR function together with its `Exp10Spec64CR`. -/
structure CertifiedExp10CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Exp10Spec64CR fn.run

/-- The promise of the binary64 interval `exp10` (`mathri_exp10_in`): a strict enclosure
(`Mathri.F64.EnclX`) of `10^x` for every finite `x`, `[+∞, +∞]` at `+∞`, `[+0, +0]` at `-∞`, NaN
ends at a NaN. -/
def Exp10Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 ((10 : ℝ) ^ F64.val x)) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧ f ninf64 = (zero64, zero64)

/-- A binary64 MathriIR interval function together with its `Exp10Spec64In`. -/
structure CertifiedExp10In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Exp10Spec64In fn.run

end Mathri.Exp10
