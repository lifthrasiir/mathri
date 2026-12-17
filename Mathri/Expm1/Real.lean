/-
Facts about `e^x - 1` for the `expm1` programs.

* `expm1_taylor3`, `expm1_taylor5`: Taylor's polynomials of degree 3 and 5 against `e^x - 1`,
  for `|x| ≤ 1`.
* `abs_expm1_ge`: `|e^x - 1| ≥ |x|·(1 - |x|)` for `|x| ≤ 1`.
* `exp_le_expm1`: `e^x ≤ 1025·|e^x - 1|` from `|x| ≥ 2^-10` on: the relative error of `e^x`
  grows at most 1025 times in `e^x - 1`.
* `expm1_pos_iff`, `expm1_neg_iff`: the sign of `e^x - 1` is that of `x`.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Mathri.Expm1

open Finset

/-- Taylor's polynomial of degree 3. -/
theorem expm1_taylor3 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - (x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 * (5 / 96) := by
  have h := Real.exp_bound hx (n := 4) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  have e : Real.exp x - 1 - (x + x ^ 2 / 2 + x ^ 3 / 6) =
      Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by ring
  rw [e]
  convert h using 2

/-- Taylor's polynomial of degree 5. -/
theorem expm1_taylor5 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - (x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)| ≤
      |x| ^ 6 * (1 / 600) := by
  have h := Real.exp_bound hx (n := 6) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  have e : Real.exp x - 1 - (x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) =
      Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) := by ring
  rw [e]
  refine h.trans ?_
  have : (0 : ℝ) ≤ |x| ^ 6 := by positivity
  nlinarith [this]

/-- `|e^x - 1 - x| ≤ x²` for `|x| ≤ 1`. -/
theorem expm1_lin {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1 - x| ≤ x ^ 2 := by
  have h := Real.exp_bound hx (n := 2) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  have e : Real.exp x - 1 - x = Real.exp x - (1 + x) := by ring
  rw [e]
  refine h.trans ?_
  have : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  nlinarith [this]

/-- `|e^x - 1| ≥ |x|·(1 - |x|)` for `|x| ≤ 1`. -/
theorem abs_expm1_ge {x : ℝ} (hx : |x| ≤ 1) : |x| * (1 - |x|) ≤ |Real.exp x - 1| := by
  have h := expm1_lin hx
  have h1 : |x| - x ^ 2 ≤ |Real.exp x - 1| := by
    have e : |x| - |Real.exp x - 1| ≤ |Real.exp x - 1 - x| := by
      have := abs_sub_abs_le_abs_sub x (Real.exp x - 1)
      rwa [abs_sub_comm x] at this
    linarith only [e, h]
  have : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
  nlinarith only [h1, this]

/-- The sign of `e^x - 1`. -/
theorem expm1_pos_iff {x : ℝ} : 0 < Real.exp x - 1 ↔ 0 < x := by
  rw [sub_pos, Real.one_lt_exp_iff]

theorem expm1_neg_iff {x : ℝ} : Real.exp x - 1 < 0 ↔ x < 0 := by
  rw [sub_neg, Real.exp_lt_one_iff]

/-- **`e^x ≤ 1025·|e^x - 1|` from `|x| ≥ 2^-10` on.** -/
theorem exp_le_expm1 {x : ℝ} (hx : 1 / 2 ^ 10 ≤ |x|) :
    Real.exp x ≤ 1025 * |Real.exp x - 1| := by
  have he := Real.exp_pos x
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    rw [abs_of_pos (expm1_pos_iff.2 (by linarith only [hx]))]
    -- `(e^x - 1)(1 + x) ≥ x·e^x` from `1 + x ≤ e^x`
    have h1 := Real.add_one_le_exp x
    have h3 : x * Real.exp x ≤ (Real.exp x - 1) * (1 + x) := by nlinarith only [h1]
    have h4 : (1 + x) * Real.exp x ≤ 1025 * (x * Real.exp x) := by nlinarith only [hx, he]
    have h5 : (1 + x) * Real.exp x ≤ (1 + x) * (1025 * (Real.exp x - 1)) := by
      nlinarith only [h3, h4]
    exact le_of_mul_le_mul_left h5 (by linarith only [h0])
  · rw [abs_of_neg h0] at hx
    rw [abs_of_neg (expm1_neg_iff.2 h0)]
    -- `e^x ≤ 1/(1 - x) ≤ 1024/1025`
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 : (1 - x) * Real.exp x ≤ 1 := by nlinarith only [h1, h2, he]
    have h4 : (1 + 1 / 2 ^ 10) * Real.exp x ≤ 1 := by nlinarith only [h3, hx, he]
    nlinarith only [h4]

end Mathri.Expm1
