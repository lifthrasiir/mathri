/-
The promises of `rgamma` in binary32 and binary64.

`rgamma x` is `1/Γ(x)`, entire: `0` at `0` and the negative integers, the poles of `Γ`. `±0` give `±0`,
the negative integers `+0`, `+∞` the limit `+0`; `-∞`, where there is no limit, and NaN give NaN.
`1/Γ` leaves the finite range between the integers from `x ≈ -33.4` (binary32), `≈ -169.5` (binary64) down:
there the result is `±∞`, of the sign of `1/Γ(x)`, only if the largest finite value is within the stated ulps
of `1/Γ(x)` or below it in magnitude (`Mathri.Pow.Close32`, `Mathri.F64.Close64`). It underflows to
subnormal values and zeros from `x ≈ 35` (binary32), `≈ 171` (binary64) up.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.IR
public import Mathri.Pow.Spec
public import Mathri.Special.Rgamma.Real

@[expose] public section

namespace Mathri.Special.Rgamma

open FloatLib.Floats

/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- `rgamma` on `±0`, `±∞` and NaN, and at the negative integers (binary32). -/
def RgammaEnds32 (f : Binary32 → Binary32) : Prop :=
  f F32.zero32 = F32.zero32 ∧
  f nzero32 = nzero32 ∧
  f F32.inf32 = F32.zero32 ∧
  ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℕ, 0 < n → F32.val x = -(n : ℝ) → f x = F32.zero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `1/Γ(x)` on every finite input, or `±∞` where a value within `2^p` ulp of
it lies beyond the largest finite binary32 (`Mathri.Pow.Close32`), and the ends. -/
def RgammaSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → Pow.Close32 (f x) (rgammaR (F32.val x)) p) ∧ RgammaEnds32 f

/-- A binary32 MathriIR function together with its `RgammaSpec32`. -/
structure CertifiedRgamma32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : RgammaSpec32 fn.run p

/-- `-0` in binary64. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- `rgamma` on `±0`, `±∞` and NaN, and at the negative integers (binary64). -/
def RgammaEnds64 (f : Binary64 → Binary64) : Prop :=
  f F64.zero64 = F64.zero64 ∧
  f nzero64 = nzero64 ∧
  f F64.inf64 = F64.zero64 ∧
  ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℕ, 0 < n → F64.val x = -(n : ℝ) → f x = F64.zero64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `1/Γ(x)` on every finite input, or `±∞` where a value within `2^p` ulp of
it lies beyond the largest finite binary64 (`Mathri.F64.Close64`), and the ends. -/
def RgammaSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.Close64 (f x) (rgammaR (F64.val x)) p) ∧ RgammaEnds64 f

/-- A binary64 MathriIR function together with its `RgammaSpec64`. -/
structure CertifiedRgamma64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : RgammaSpec64 fn.run p

end Mathri.Special.Rgamma
