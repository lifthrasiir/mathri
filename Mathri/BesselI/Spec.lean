/-
The promises of `i0f` and `i1f`, the modified Bessel functions of the first kind `I₀` and `I₁`, by their
power series.

`I₀` is even and at least 1, `I₁` is odd. Both leave the finite range from `|x| ≈ 91.9` on: where the
value is at least `2^128` in magnitude the result is `±∞`, as `RN` gives under IEEE 754; no binary32 has
its value between the overflow threshold `2^128 - 2^103` and `2^128`. `±∞` give `+∞` (`I₀`) and `±∞`
(`I₁`), NaN gives NaN, and `I₁` returns `±0` on `±0`.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathri.F32.EFT
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace Mathri.BesselI

open Mathri.F32 FloatLib.Floats

/-- `I₀ v = Σ (v/2)^(2k)/k!²`. -/
noncomputable def i0R (v : ℝ) : ℝ := ∑' k : ℕ, (v / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)

/-- `I₁ v = Σ (v/2)^(2k+1)/(k!·(k+1)!)`. -/
noncomputable def i1R (v : ℝ) : ℝ :=
  ∑' k : ℕ, (v / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/-- `i0f` past the overflow threshold, on NaN and `±∞`. -/
def I0Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 2 ^ 128 ≤ i0R (val x) → f x = inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = inf32

/-- Within `2^p` binary32 ulp of `I₀ x` where `I₀ x < 2^128`. -/
def I0Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → i0R (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - i0R (val x)| ≤ 2 ^ p * ulp (i0R (val x))) ∧
  I0Ends32 f

/-- `i1f` past the overflow threshold, on NaN, `±∞` and `±0`. -/
def I1Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 2 ^ 128 ≤ i1R (val x) → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → i1R (val x) ≤ -2 ^ 128 → f x = ninf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = ninf32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `I₁ x` where `|I₁ x| < 2^128`. -/
def I1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |i1R (val x)| < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - i1R (val x)| ≤ 2 ^ p * ulp (i1R (val x))) ∧
  I1Ends32 f

/-- A binary32 MathriIR function together with its `I0Spec32`. -/
structure CertifiedI0f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : I0Spec32 fn.run p

/-- A binary32 MathriIR function together with its `I1Spec32`. -/
structure CertifiedI1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : I1Spec32 fn.run p

end Mathri.BesselI
