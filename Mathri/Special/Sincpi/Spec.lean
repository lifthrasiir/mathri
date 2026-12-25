/-
The promises of `sincpi` in binary32 and binary64.

`sincpi x` is `sin(πx)/(πx)`, with `1` at `0` (the normalized `sinc`): at most 1 in magnitude, and
`0` at every nonzero integer, where the result is a zero (its sign is not promised). `±0` give `1`,
`±∞` give the limit `+0`, NaN gives NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F32.Directed
public import Mathri.F64.EFT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

namespace Mathri.Special.Sincpi

open FloatLib.Floats

/-- `sin(πv)/(πv)`, `1` at `0`. -/
noncomputable def sincpiR (v : ℝ) : ℝ := Real.sinc (Real.pi * v)

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- `sincpi` on `±0`, `±∞` and NaN, and at the integers (binary32). -/
def SincpiEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = one32) ∧
  f F32.inf32 = F32.zero32 ∧
  f F32.ninf32 = F32.zero32 ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, n ≠ 0 → F32.val x = n → F32.val (f x) = 0) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `sincpi x` on every finite input, and the ends. -/
def SincpiSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - sincpiR (F32.val x)| ≤ 2 ^ p * F32.ulp (sincpiR (F32.val x))) ∧
  SincpiEnds32 f

/-- A binary32 MathriIR function together with its `SincpiSpec32`. -/
structure CertifiedSincpi32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : SincpiSpec32 fn.run p

/-- Correct rounding: `RN(sincpi x)` on every finite input, and the ends. -/
def SincpiSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.Fin32 (f x) ∧
    F32.val (f x) = Formats.BinaryInterchange.Model.roundAt F32.fmt (sincpiR (F32.val x))) ∧
  SincpiEnds32 f

/-- A binary32 MathriIR function together with its `SincpiSpec32CR`. -/
structure CertifiedSincpi32CR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : SincpiSpec32CR fn.run

/-- The interval version of `sincpif`: on every finite input a strict enclosure of `sincpi x`, `[+0, +0]` at
`±∞`, NaN for NaN. -/
def SincpiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.EnclX (f x).1 (f x).2 (sincpiR (F32.val x))) ∧
  f F32.inf32 = (F32.zero32, F32.zero32) ∧ f F32.ninf32 = (F32.zero32, F32.zero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR interval function together with its `SincpiSpec32In`. -/
structure CertifiedSincpi32In where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : SincpiSpec32In fn.run

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- `sincpi` on `±0`, `±∞` and NaN, and at the integers (binary64). -/
def SincpiEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = one64) ∧
  f F64.inf64 = F64.zero64 ∧
  f F64.ninf64 = F64.zero64 ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, n ≠ 0 → F64.val x = n → F64.val (f x) = 0) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `sincpi x` on every finite input, and the ends. -/
def SincpiSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - sincpiR (F64.val x)| ≤ 2 ^ p * F64.ulp (sincpiR (F64.val x))) ∧
  SincpiEnds64 f

/-- A binary64 MathriIR function together with its `SincpiSpec64`. -/
structure CertifiedSincpi64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SincpiSpec64 fn.run p

end Mathri.Special.Sincpi
