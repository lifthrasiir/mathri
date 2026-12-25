/-
What `gelu` promises, as statements over the reals: `gelu x = x·Φ(x)`, the Gaussian
error linear unit in its exact form, `Φ` the distribution function of the standard normal law,
`Φ(x) = erfc(-x/√2)/2`, with the special inputs of `Mathri.Special.Silu.Act`
(`GeluEnds64` for binary64).
-/
module

public import Mathri.Special.Silu.Act
public import Mathri.F64.EFT
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.Special.Gelu

open Mathri.Special.Silu Mathri.F32 FloatLib.Floats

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

/-! ## binary64 -/

/-- `gelu` on NaN, `±∞` and `±0`: `+∞ → +∞`, `-∞ → -0`, `±0 → ±0`. -/
def GeluEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x8000000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `gelu x` on every finite input. -/
def GeluSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - gelu (F64.val x)| ≤ 2 ^ p * F64.ulp (gelu (F64.val x))) ∧
  GeluEnds64 f

/-- `gelu x` correctly rounded to nearest-even, on every finite input. -/
def GeluSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (gelu (F64.val x))) ∧
  GeluEnds64 f

/-- A binary64 MathriIR function together with its `GeluSpec64`. -/
structure CertifiedGelu where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : GeluSpec64 fn.run p

end Mathri.Special.Gelu
