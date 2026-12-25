/-
What the binary32 Fresnel integrals promise, as statements over the reals:
`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that tend to `±1/2`.
`±0` give `±0`, `±∞` give `±1/2` and NaN gives NaN.
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.Special
public import Mathri.F32.EFT
public import Mathri.IR.Mode
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Fresnel

open Mathri.F32 FloatLib.Floats

/-- `S(x) = ∫₀ˣ sin(πt²/2) dt`. -/
noncomputable def fresnelS (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin (Real.pi / 2 * t ^ 2)

/-- `C(x) = ∫₀ˣ cos(πt²/2) dt`. -/
noncomputable def fresnelC (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.cos (Real.pi / 2 * t ^ 2)

/-- `S` (`false`) or `C` (`true`). -/
noncomputable def fresnel : Bool → ℝ → ℝ
  | false => fresnelS
  | true => fresnelC

/-- Within `2^p` binary32 ulp on every finite input, and the special inputs. -/
def FresnelSpec32 (c : Bool) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - fresnel c (val x)| ≤ 2 ^ p * ulp (fresnel c (val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0xbf000000 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- A binary32 MathriIR function together with its `FresnelSpec32`. -/
structure CertifiedFresnel (c : Bool) where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : FresnelSpec32 c fn.run p

end Mathri.Special.Fresnel
