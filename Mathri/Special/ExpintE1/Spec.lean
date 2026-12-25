/-
The promises of `expint_e1`, the exponential integral `E₁(x) = ∫ₓ^∞ e^(-t)/t dt` for `x > 0`
(`expintE1R`).

`E₁` is positive and decreasing, about `-γ - ln x` near `0` and about `e^(-x)/x` for large `x`. No
binary32 overflows; from `x ≈ 99.4` on the result underflows to `+0`. `±0` give `+∞`, `+∞` gives `+0`,
and NaN and every `x < 0` give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Mathri.Special.ExpintE1

open Mathri.F32 FloatLib.Floats

/-- The exponential integral, `∫ₓ^∞ e^(-t)/t dt`. -/
noncomputable def expintE1R (x : ℝ) : ℝ := ∫ t in Set.Ioi x, Real.exp (-t) / t

/-- On NaN, `±∞`, `±0` and below `0`: common to every binary32 promise. -/
def ExpintE1Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = zero32 ∧ ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `E₁(x)` on every finite positive input, and the ends. -/
def ExpintE1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ |val (f x) - expintE1R (val x)| ≤ 2 ^ p * ulp (expintE1R (val x))) ∧
  ExpintE1Ends32 f

/-- A binary32 MathriIR function together with its `ExpintE1Spec32`. -/
structure CertifiedExpintE1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ExpintE1Spec32 fn.run p

end Mathri.Special.ExpintE1
