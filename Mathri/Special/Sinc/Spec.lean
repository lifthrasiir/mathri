/-
The promises of `sinc` in binary32 and binary64.

`sinc` is `sin x / x`, with `1` at `0` (Mathlib's `Real.sinc`), the spherical Bessel function `j0`: at most 1 in magnitude,
with a zero at every nonzero multiple of `π`, none of which is a value of the format. `±0` give `1`,
`±∞` give the limit `+0`, NaN gives NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F64.EFT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

namespace Mathri.Special.Sinc

open FloatLib.Floats

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- `sinc` on `±0`, `±∞` and NaN (binary32). -/
def SincEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = one32) ∧
  f F32.inf32 = F32.zero32 ∧
  f F32.ninf32 = F32.zero32 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `sinc x` on every finite input, and the ends. -/
def SincSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - Real.sinc (F32.val x)| ≤ 2 ^ p * F32.ulp (Real.sinc (F32.val x))) ∧
  SincEnds32 f

/-- A binary32 MathriIR function together with its `SincSpec32`. -/
structure CertifiedSinc32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : SincSpec32 fn.run p

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- `sinc` on `±0`, `±∞` and NaN (binary64). -/
def SincEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = one64) ∧
  f F64.inf64 = F64.zero64 ∧
  f F64.ninf64 = F64.zero64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `sinc x` on every finite input, and the ends. -/
def SincSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - Real.sinc (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.sinc (F64.val x))) ∧
  SincEnds64 f

/-- A binary64 MathriIR function together with its `SincSpec64`. -/
structure CertifiedSinc64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SincSpec64 fn.run p

end Mathri.Special.Sinc
