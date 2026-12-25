/-
What a binary32 `gelu` promises, as statements over the reals: `gelu x = x·Φ(x)`, the Gaussian
error linear unit in its exact form, `Φ` the distribution function of the standard normal law,
`Φ(x) = erfc(-x/√2)/2`, with the special inputs of `Mathri.Silu.Act`.
-/
module

public import Mathri.Silu.Act
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.Gelu

open Mathri.Silu Mathri.F32 FloatLib.Floats

/-- The distribution function of the standard normal law, `Φ(x) = erfc(-x/√2)/2`. -/
noncomputable def ncdf (x : ℝ) : ℝ := FloatLib.Numerics.erfc (-x / √2) / 2

/-- `gelu x = x·Φ(x)`. -/
noncomputable def gelu (x : ℝ) : ℝ := x * ncdf x

theorem gelu_zero : gelu 0 = 0 := by unfold gelu; rw [zero_mul]

/-- Within `2^p` binary32 ulp of `gelu x`. -/
def GeluSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop := ActSpec32 gelu f p

/-- `gelu x` correctly rounded to nearest-even. -/
def GeluSpec32CR (f : Binary32 → Binary32) : Prop := ActSpec32CR gelu f

/-- `gelu x` correctly rounded in the mode `m`. -/
def GeluSpec32RM (m : Mathri.IR.Mode) (f : Binary32 → Binary32) : Prop := ActSpec32RM m gelu f

/-- A strict enclosure of `gelu x`. -/
def GeluSpec32In (f : Binary32 → Binary32 × Binary32) : Prop := ActSpec32In gelu f

/-- A binary32 MathriIR function together with its `GeluSpec32CR`. -/
structure CertifiedGelufCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : GeluSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `GeluSpec32In`. -/
structure CertifiedGelufIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : GeluSpec32In fn.run

end Mathri.Gelu
