/-
The promises of `log_ndtr`, the logarithm of the standard normal distribution function
`Φ(x) = 1/√(2π)·∫_(-∞)^x e^(-t²/2) dt` (`ndtrR`).

`log Φ` is negative and increasing, about `-x²/2` for `x → -∞` and about `-(1 - Φ(x))` for `x → +∞`.
Every finite binary32 above `-2^64.5` has a finite result. Below, `log Φ(x) ≤ -2^128` and the
functions return `-∞` in round-to-nearest. NaN gives NaN, `+∞` gives `+0` and `-∞` gives `-∞`.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Mathri.LogNdtr

open Mathri.F32 FloatLib.Floats MeasureTheory

/-- `Φ(x)`, the standard normal distribution function. -/
noncomputable def ndtrR (x : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2)

/-- `log Φ(x)`. -/
noncomputable def logNdtrR (x : ℝ) : ℝ := Real.log (ndtrR x)

/-- On NaN and `±∞`, and where the result overflows in round-to-nearest. -/
def LogNdtrEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → logNdtrR (val x) ≤ -2 ^ 128 → f x = ninf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = zero32 ∧ f ninf32 = ninf32

/-- Within `2^p` binary32 ulp of `log Φ(x)` where that is above `-2^128`, and the ends. -/
def LogNdtrSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → -2 ^ 128 < logNdtrR (val x) →
    Fin32 (f x) ∧ |val (f x) - logNdtrR (val x)| ≤ 2 ^ p * ulp (logNdtrR (val x))) ∧
  LogNdtrEnds32 f

/-- A binary32 MathriIR function together with its `LogNdtrSpec32`. -/
structure CertifiedLogNdtrf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : LogNdtrSpec32 fn.run p

end Mathri.LogNdtr
