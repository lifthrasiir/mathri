/-
The three functions `cot = cos/sin`, `csc = 1/sin` and `sec = 1/cos` as one quotient `N/D`
(`Kind.F`): the programs of `cot`, `csc` and `sec` share their proofs in it.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Cot

/-- The function: `cot`, `csc` or `sec`. -/
inductive Kind where
  | cot | csc | sec
  deriving DecidableEq

/-- The numerator. -/
noncomputable def Kind.N : Kind → ℝ → ℝ
  | .cot => Real.cos
  | _ => fun _ => 1

/-- The denominator. -/
noncomputable def Kind.D : Kind → ℝ → ℝ
  | .sec => Real.cos
  | _ => Real.sin

/-- The function. -/
noncomputable def Kind.F (k : Kind) (x : ℝ) : ℝ := k.N x / k.D x

/-- `cot` and `csc` are odd, `sec` is even. -/
def Kind.odd : Kind → Bool
  | .sec => false
  | _ => true

theorem Kind.F_neg (k : Kind) (x : ℝ) : k.F (-x) = if k.odd = true then -k.F x else k.F x := by
  cases k <;> simp [Kind.F, Kind.N, Kind.D, Kind.odd, div_neg]

theorem Kind.abs_D_abs (k : Kind) (x : ℝ) : |k.D (|x|)| = |k.D x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]; cases k <;> simp [Kind.D]

theorem Kind.abs_F_abs (k : Kind) (x : ℝ) : |k.F (|x|)| = |k.F x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, k.F_neg]; split_ifs
    · rw [abs_neg]
    · rfl

end Mathri.Special.Cot
