/-
The promises of `asech`, the inverse hyperbolic secant `arcosh(1/x)`.

`asech x` is defined on `(0, 1]`, with `asech 1 = +0`. The pole `0` gives `+∞` for both signs of the
zero, as `log` gives `-∞`; every other input (`x < 0`, `x > 1`, `±∞`, NaN) gives a NaN.
-/
module

public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F32.Special
public import Mathri.F64.EFT
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.Asech

open FloatLib.Floats

/-- `arcosh(1/v)`. -/
noncomputable def asechR (v : ℝ) : ℝ := Real.arcosh v⁻¹

/-- `asechf` at `1`, on `±0` and off `[0, 1]`. -/
def AsechEnds32 (f : Binary32 → Binary32) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3f800000) = F32.zero32 ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = F32.inf32) ∧
  (∀ x : Binary32, ¬ (F32.Fin32 x ∧ 0 ≤ F32.val x ∧ F32.val x ≤ 1) → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `asech x` on every finite `0 < x < 1`, and the ends. -/
def AsechSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x < 1 →
    F32.Fin32 (f x) ∧ |F32.val (f x) - asechR (F32.val x)| ≤ 2 ^ p * F32.ulp (asechR (F32.val x))) ∧
  AsechEnds32 f

/-- `asech` at `1`, on `±0` and off `[0, 1]`. -/
def AsechEnds64 (f : Binary64 → Binary64) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = F64.zero64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = F64.inf64) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ 0 ≤ F64.val x ∧ F64.val x ≤ 1) → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `asech x` on every finite `0 < x < 1`, and the ends. -/
def AsechSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.val x < 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - asechR (F64.val x)| ≤ 2 ^ p * F64.ulp (asechR (F64.val x))) ∧
  AsechEnds64 f

/-- A binary32 MathriIR function together with its `AsechSpec32`. -/
structure CertifiedAsechf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AsechSpec32 fn.run p

/-- A binary64 MathriIR function together with its `AsechSpec64`. -/
structure CertifiedAsech where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AsechSpec64 fn.run p

end Mathri.Special.Asech
