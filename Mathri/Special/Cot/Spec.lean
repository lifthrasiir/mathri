/-
The promises of `cot`, the cotangent `cos x / sin x` (`Real.cot`), and the shape they share with
those of `csc`: an odd function `F` with its only pole among the binary32 inputs at `0`.

`cot(±0) = ±∞`, and NaN and `±∞` give NaN. No other binary32 is a multiple of `π`, so
`cot x` is a real number at every other finite input. It leaves the finite range only near `0`, where
`|cot x| ≈ 1/|x|`: for `0 < |x| ≤ 2^-128` (binary64: `2^-1024`). Past the largest finite value the functions give `±∞` or
`±` that value, as the rounding modes of IEEE 754 do.
-/
module

public import Mathri.Tgamma.Spec
public import Mathri.F64.Result
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.F32 FloatLib.Floats
open Mathri.Tgamma (Ovf nzero32)

/-- `±∞` at `±0`, NaN at NaN and `±∞`. -/
def PoleEnds32 (f : Binary32 → Binary32) : Prop :=
  f zero32 = inf32 ∧ f nzero32 = ninf32 ∧
  (∀ x : Binary32, ¬ Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `F x` at every finite `x ≠ 0` up to the largest finite binary32, an
overflow past it, and the ends. -/
def PoleSpec32 (F : ℝ → ℝ) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 →
    (|F (val x)| ≤ maxR →
      Fin32 (f x) ∧ |val (f x) - F (val x)| ≤ 2 ^ p * ulp (F (val x))) ∧
    (maxR < |F (val x)| → Ovf (F (val x)) (f x))) ∧
  PoleEnds32 f

/-- Correct rounding of `F x` to nearest at every finite `x ≠ 0` (`F32.IsRound`: the overflow
included), and the ends. -/
def PoleSpec32CR (F : ℝ → ℝ) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound .nearest (F (val x)) (f x)) ∧ PoleEnds32 f

/-- The interval version: at every finite `x ≠ 0` a strict enclosure of `F x`
(`Mathri.F32.EnclX`; `[M, +∞]` or `[-∞, -M]` past the largest finite value `M`), `[±∞, ±∞]` at `±0`,
NaN ends at NaN and `±∞`. -/
def PoleSpec32In (F : ℝ → ℝ) (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → EnclX (f x).1 (f x).2 (F (val x))) ∧
  f zero32 = (inf32, inf32) ∧ f nzero32 = (ninf32, ninf32) ∧
  (∀ x : Binary32, ¬ Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR function that is correctly rounded to `F` (`PoleSpec32CR`). -/
structure CertifiedPolefCR (F : ℝ → ℝ) where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : PoleSpec32CR F fn.run

/-- A binary32 MathriIR interval function that encloses `F` strictly (`PoleSpec32In`). -/
structure CertifiedPolefIn (F : ℝ → ℝ) where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : PoleSpec32In F fn.run

/-! ## binary64 -/

/-- Within `2^p` binary64 ulp of `F x` at every finite `x ≠ 0`, or `±∞` where a value within `2^p` ulp
of it lies beyond the largest finite binary64 (`Mathri.F64.Close64`); `±∞` at `±0`, NaN at NaN and
`±∞`. -/
def PoleSpec64 (F : ℝ → ℝ) (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → F64.Close64 (f x) (F (F64.val x)) p) ∧
  f (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
    ExecFloat.Binary.ofNatBits 0xfff0000000000000 ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `PoleSpec64`. -/
structure CertifiedPole (F : ℝ → ℝ) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : PoleSpec64 F fn.run p

end Mathri.Special.Cot
