/-
`sinh v / v` around the overflow threshold of binary64: the word `0x408668687662925b`
(`x0 = 6307247359693403/2^43`) is the last one below it.
-/
module

public import Mathri.Sinhc.Spec
import Mathri.Sinhc.Real
import Mathri.Real.Exp2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Sinhc

open Finset

/-- Taylor's sum of `e^(-r)` to degree 15. -/
theorem exp_neg_near15 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    |Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 - r ^ 5 / 120 + r ^ 6 / 720 -
      r ^ 7 / 5040 + r ^ 8 / 40320 - r ^ 9 / 362880 + r ^ 10 / 3628800 - r ^ 11 / 39916800 +
      r ^ 12 / 479001600 - r ^ 13 / 6227020800 + r ^ 14 / 87178291200 - r ^ 15 / 1307674368000)| ≤
      1 / 2 ^ 58 := by
  have h := Real.exp_bound (x := -r) (by rw [abs_neg, abs_of_nonneg h0]; linarith only [h1]) (n := 16)
    (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  have s : ∑ i ∈ range 16, (-r) ^ i / (i.factorial : ℝ) = 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 -
      r ^ 5 / 120 + r ^ 6 / 720 - r ^ 7 / 5040 + r ^ 8 / 40320 - r ^ 9 / 362880 + r ^ 10 / 3628800 -
      r ^ 11 / 39916800 + r ^ 12 / 479001600 - r ^ 13 / 6227020800 + r ^ 14 / 87178291200 -
      r ^ 15 / 1307674368000 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s] at h
  refine h.trans ?_
  have h2 : r ^ 16 ≤ (1 / 2) ^ 16 := pow_le_pow_left₀ h0 h1 16
  have h3 : ((Nat.succ 16 : ℕ) / ((Nat.factorial 16 : ℕ) * (16 : ℕ)) : ℝ) ≤ 1 / 2 ^ 42 := by
    simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast; norm_num
  calc r ^ 16 * ((Nat.succ 16 : ℕ) / ((Nat.factorial 16 : ℕ) * (16 : ℕ)) : ℝ) ≤
        (1 / 2) ^ 16 * (1 / 2 ^ 42) := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = 1 / 2 ^ 58 := by norm_num

theorem two_1035 : (2 : ℝ) ^ 1035 = 2048 * 2 ^ 1024 := by
  rw [show 1035 = 11 + 1024 by norm_num, pow_add]; norm_num

/-- Up to `x0`, `sinh v / v ≤ 2^1024·(1 - 2^-44)`. -/
theorem ovf_lo64 {v : ℝ} (h0 : 0 < v) (hv : v ≤ 6307247359693403 / 2 ^ 43) :
    Real.sinh v / v ≤ 2 ^ 1024 * (1 - 1 / 2 ^ 44) := by
  have hP : (4 : ℝ) ≤ 2 ^ 1024 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hE : Real.exp (6307247359693403 / 2 ^ 43) ≤
      2 * (2 ^ 1024 * (1 - 1 / 2 ^ 44)) * (6307247359693403 / 2 ^ 43) := by
    obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
    have hL : (Mathri.Real.ln2Lo : ℝ) = 235865763225513294137944142764154484399 / 2 ^ 128 := by
      unfold Mathri.Real.ln2Lo; push_cast; ring
    rw [hL] at l1
    rw [exp_shift 1035, two_1035]
    have h1 : Real.exp (6307247359693403 / 2 ^ 43 - (1035 : ℕ) * Real.log 2) ≤
        Real.exp (-(3563248279883 / 10000000000000)) := by
      apply Real.exp_le_exp.2; push_cast; norm_num at l1 ⊢; linarith only [l1]
    have h2 := (abs_le.1 (exp_neg_near15 (r := 3563248279883 / 10000000000000) (by norm_num)
      (by norm_num))).2
    generalize Real.exp (6307247359693403 / 2 ^ 43 - (1035 : ℕ) * Real.log 2) = e1 at h1 ⊢
    generalize Real.exp (-(3563248279883 / 10000000000000)) = e2 at h1 h2
    have h3 : 1024 * e1 ≤ (1 - 1 / 2 ^ 44) * (6307247359693403 / 2 ^ 43) := by
      norm_num at h2 ⊢; linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hP] : (0 : ℝ) ≤ 2 * 2 ^ 1024)
    generalize (2 : ℝ) ^ 1024 = P at *
    linarith only [h4]
  refine sinhc_le_of_exp ?_ hE h0 hv
  generalize (2 : ℝ) ^ 1024 = P at *
  norm_num
  linarith only [hP]

/-- From the next binary64 on, `sinh v / v ≥ 2^1024`. -/
theorem ovf_hi64 {v : ℝ} (hv : 6307247359693404 / 2 ^ 43 ≤ v) : 2 ^ 1024 ≤ Real.sinh v / v := by
  have hP : (2 : ℝ) ^ 100 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  refine sinhc_ge_of_exp (by norm_num) (one_le_pow₀ (by norm_num)) ?_ hv
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL : (Mathri.Real.ln2Hi : ℝ) = 235865763225513294137944142764154484401 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Hi; push_cast; ring
  rw [hL] at l2
  rw [exp_shift 1035, two_1035]
  have h1 : Real.exp (-(356324827988206438 / 1000000000000000000)) ≤
      Real.exp (6307247359693404 / 2 ^ 43 - (1035 : ℕ) * Real.log 2) := by
    apply Real.exp_le_exp.2; push_cast; norm_num at l2 ⊢; linarith only [l2]
  have h2 := (abs_le.1 (exp_neg_near15 (r := 356324827988206438 / 1000000000000000000) (by norm_num)
    (by norm_num))).1
  generalize Real.exp (6307247359693404 / 2 ^ 43 - (1035 : ℕ) * Real.log 2) = e1 at h1 ⊢
  generalize Real.exp (-(356324827988206438 / 1000000000000000000)) = e2 at h1 h2
  have h3 : 6307247359693404 / 2 ^ 43 + 1 / 2 ^ 60 ≤ 1024 * e1 := by
    norm_num at h2 ⊢; linarith only [h1, h2]
  have h4 := mul_le_mul_of_nonneg_left h3 (le_trans (by positivity) hP : (0 : ℝ) ≤ 2 ^ 1024)
  generalize (2 : ℝ) ^ 1024 = P at *
  norm_num at hP h4 ⊢
  linarith only [h4, hP]

/-- `sinh` and `cosh` below `2^700` up to `360`. -/
theorem sinh_cosh_small {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 360) :
    |Real.sinh h| < 2 ^ 1024 ∧ Real.cosh h < 2 ^ 1024 ∧ Real.cosh h ≤ 2 ^ 700 := by
  have e1 : Real.exp h ≤ 2 ^ 699 := by
    calc Real.exp h ≤ Real.exp ((360 : ℕ) * 1) := Real.exp_le_exp.2 (by push_cast; linarith only [h1])
      _ = Real.exp 1 ^ 360 := by rw [Real.exp_nat_mul]
      _ ≤ 3 ^ 360 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ ≤ 2 ^ 699 := by norm_num
  have e2 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
  have p1 : (1 : ℝ) ≤ 2 ^ 699 := one_le_pow₀ (by norm_num)
  have p2 : (2 : ℝ) ^ 700 = 2 * 2 ^ 699 := by rw [pow_succ]; ring
  have p3 : (2 : ℝ) ^ 700 < 2 ^ 1024 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have c : Real.cosh h ≤ 2 ^ 700 := by
    rw [Real.cosh_eq, p2]; linarith only [e1, e2, p1]
  refine ⟨?_, c.trans_lt p3, c⟩
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 h0)]
  exact ((Real.sinh_lt_cosh (x := h)).le.trans c).trans_lt p3

end Mathri.Sinhc
