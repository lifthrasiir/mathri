/-
The promises of `shi`, the hyperbolic sine integral `Shi(x) = ∫₀ˣ sinh(t)/t dt` (`shiR`).

`Shi` is odd and increasing, with `Shi(x) ≈ x` near `0` and `Shi(x) ≈ e^x/(2x)` for large `x`: from
`|Shi(x)| ≥ 2^128` (binary32, `|x| ≥ 93.9479…`) on, the functions return `±∞`. NaN gives NaN, `±0` give
`±0`, and `±∞` give `±∞`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Shi

open Mathri.F32 FloatLib.Floats

/-- The hyperbolic sine integral, `∫₀ˣ sinh(t)/t dt`. -/
noncomputable def shiR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sinh t / t

/-- On NaN, `±∞` and `±0`: common to every binary32 promise. -/
def ShiEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = ninf32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Where the result overflows in round-to-nearest. -/
def ShiOver32 (f : Binary32 → Binary32) : Prop :=
  ∀ x : Binary32, Fin32 x →
    (2 ^ 128 ≤ shiR (val x) → f x = inf32) ∧ (shiR (val x) ≤ -2 ^ 128 → f x = ninf32)

/-- Within `2^p` binary32 ulp of `Shi(x)` where that is below `2^128` in magnitude, `±∞` from there
on, and the ends. -/
def ShiSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |shiR (val x)| < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - shiR (val x)| ≤ 2 ^ p * ulp (shiR (val x))) ∧
  ShiOver32 f ∧ ShiEnds32 f

/-- A binary32 MathriIR function together with its `ShiSpec32`. -/
structure CertifiedShif where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ShiSpec32 fn.run p

end Mathri.Special.Shi
