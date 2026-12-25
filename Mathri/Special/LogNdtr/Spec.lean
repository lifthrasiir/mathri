/-
The promises of `log_ndtr`, the logarithm of the standard normal distribution function
`Φ(x) = 1/√(2π)·∫_(-∞)^x e^(-t²/2) dt` (`ndtrR`).

`log Φ` is negative and increasing, about `-x²/2` for `x → -∞` and about `-(1 - Φ(x))` for `x → +∞`.
Every finite binary32 above `-2^64.5` has a finite result. Below, `log Φ(x) ≤ -2^128` and the
functions return `-∞` in round-to-nearest; in binary64 the bounds are `-2^512.5` and `-2^1024`. NaN
gives NaN, `+∞` gives `+0` and `-∞` gives `-∞`.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathri.F64.EFT
public import Mathri.F64.Special
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Mathri.Special.LogNdtr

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

/-! ## binary64 -/

/-- Within `2^p` binary64 ulp of `log Φ(x)` where that is above `-2^1024`, `-∞` from there on; NaN
for NaN, `+0` at `+∞` and `-∞` at `-∞`. -/
def LogNdtrSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -2 ^ 1024 < logNdtrR (F64.val x) →
    F64.Fin64 (f x) ∧ |F64.val (f x) - logNdtrR (F64.val x)| ≤ 2 ^ p * F64.ulp (logNdtrR (F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → logNdtrR (F64.val x) ≤ -2 ^ 1024 → f x = F64.ninf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = F64.ninf64

/-- A binary64 MathriIR function together with its `LogNdtrSpec64`. -/
structure CertifiedLogNdtr where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : LogNdtrSpec64 fn.run p

end Mathri.Special.LogNdtr
