/-
The promises of `sinhc` in binary32 and binary64.

`sinhc x` is `sinh x / x`, with `1` at `0`: at least 1, and past the largest finite value from
`|x| ≈ 93.96` (binary32), `≈ 717` (binary64) on, where the result is `+∞`, as `RN` gives under IEEE 754.
No value of the format has `sinhc x` between the overflow threshold and `2^128` (`2^1024`).
`±0` give `1`, `±∞` give `+∞`, NaN gives NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F64.EFT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Mathri.Sinhc

open FloatLib.Floats

/-- `sinh v / v`, `1` at `0`. -/
noncomputable def sinhcR (v : ℝ) : ℝ := if v = 0 then 1 else Real.sinh v / v

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- `sinhc` on `±0`, `±∞` and NaN, and past the overflow threshold (binary32). -/
def SinhcEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = one32) ∧
  f F32.inf32 = F32.inf32 ∧
  f F32.ninf32 = F32.inf32 ∧
  (∀ x : Binary32, F32.Fin32 x → 2 ^ 128 ≤ sinhcR (F32.val x) → f x = F32.inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `sinhc x` on every finite input with `sinhc x` below `2^128`, and the ends. -/
def SinhcSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → sinhcR (F32.val x) < 2 ^ 128 →
    F32.Fin32 (f x) ∧ |F32.val (f x) - sinhcR (F32.val x)| ≤ 2 ^ p * F32.ulp (sinhcR (F32.val x))) ∧
  SinhcEnds32 f

/-- A binary32 MathriIR function together with its `SinhcSpec32`. -/
structure CertifiedSinhc32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : SinhcSpec32 fn.run p

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- `sinhc` on `±0`, `±∞` and NaN, and past the overflow threshold (binary64). -/
def SinhcEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = one64) ∧
  f F64.inf64 = F64.inf64 ∧
  f F64.ninf64 = F64.inf64 ∧
  (∀ x : Binary64, F64.Fin64 x → 2 ^ 1024 ≤ sinhcR (F64.val x) → f x = F64.inf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `sinhc x` on every finite input with `sinhc x` below `2^1024`, and the ends. -/
def SinhcSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → sinhcR (F64.val x) < 2 ^ 1024 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - sinhcR (F64.val x)| ≤ 2 ^ p * F64.ulp (sinhcR (F64.val x))) ∧
  SinhcEnds64 f

/-- A binary64 MathriIR function together with its `SinhcSpec64`. -/
structure CertifiedSinhc64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SinhcSpec64 fn.run p

end Mathri.Sinhc
