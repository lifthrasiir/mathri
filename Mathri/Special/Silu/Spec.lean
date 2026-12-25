/-
What `silu` promises, as statements over the reals: `silu x = x/(1 + e^-x)`, the sigmoid
linear unit (also called swish), with the special inputs of `Mathri.Special.Silu.Act`
(`SiluEnds64` for binary64).
-/
module

public import Mathri.Special.Silu.Act
public import Mathri.F64.EFT
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.F32 FloatLib.Floats

/-- `silu x = x/(1 + e^-x)`. -/
noncomputable def silu (x : ℝ) : ℝ := x / (1 + Real.exp (-x))

theorem silu_zero : silu 0 = 0 := by unfold silu; rw [zero_div]

/-- Within `2^p` binary32 ulp of `silu x`. -/
def SiluSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop := ActSpec32 silu f p

/-- `silu x` correctly rounded to nearest-even. -/
def SiluSpec32CR (f : Binary32 → Binary32) : Prop := ActSpec32CR silu f

/-- `silu x` correctly rounded in the mode `m`. -/
def SiluSpec32RM (m : Mathri.IR.Mode) (f : Binary32 → Binary32) : Prop := ActSpec32RM m silu f

/-- A strict enclosure of `silu x`. -/
def SiluSpec32In (f : Binary32 → Binary32 × Binary32) : Prop := ActSpec32In silu f

/-- A binary32 MathriIR function together with its `SiluSpec32CR`. -/
structure CertifiedSilufCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : SiluSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `SiluSpec32In`. -/
structure CertifiedSilufIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : SiluSpec32In fn.run

/-! ## binary64 -/

/-- `silu` on NaN, `±∞` and `±0`: `+∞ → +∞`, `-∞ → -0`, `±0 → ±0`. -/
def SiluEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x8000000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `silu x` on every finite input. -/
def SiluSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - silu (F64.val x)| ≤ 2 ^ p * F64.ulp (silu (F64.val x))) ∧
  SiluEnds64 f

/-- `silu x` correctly rounded to nearest-even, on every finite input. -/
def SiluSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (silu (F64.val x))) ∧
  SiluEnds64 f

/-- A binary64 MathriIR function together with its `SiluSpec64`. -/
structure CertifiedSilu where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SiluSpec64 fn.run p

end Mathri.Special.Silu
