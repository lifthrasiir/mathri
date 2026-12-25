/-
`sinh v / v` near `0` and around the overflow threshold of binary32: the word `0x42bbeaed`
(`x0 = 12315373/2^17`) is the last one below it.
-/
module

public import Mathri.Sinhc.Spec
import Mathri.Real.Sinh
import Mathri.Real.Exp2
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Sinhc

open Finset

theorem sinhcR_of_ne {v : ℝ} (h : v ≠ 0) : sinhcR v = Real.sinh v / v := ite_eq_right h

theorem sinhcR_neg (v : ℝ) : sinhcR (-v) = sinhcR v := by
  unfold sinhcR
  rw [Real.sinh_neg, neg_div_neg_eq]
  simp only [neg_eq_zero]

theorem sinhcR_abs (v : ℝ) : sinhcR |v| = sinhcR v := by
  rcases abs_choice v with h | h <;> rw [h]
  exact sinhcR_neg v

/-- `sinhc v ≥ 1`. -/
theorem one_le_sinhcR (v : ℝ) : 1 ≤ sinhcR v := by
  rw [← sinhcR_abs]
  by_cases h0 : v = 0
  · rw [h0, abs_zero, sinhcR, ite_eq_left rfl]
  have ha : 0 < |v| := abs_pos.2 h0
  rw [sinhcR_of_ne ha.ne', le_div_iff₀ ha, one_mul]
  exact Real.self_le_sinh_iff.2 ha.le

/-- `|sinhc v - 1| ≤ v²/5` for `|v| ≤ 1`. -/
theorem sinhc_small {v : ℝ} (h : |v| ≤ 1) : |1 - sinhcR v| ≤ v ^ 2 / 5 := by
  have h1 := one_le_sinhcR v
  rw [abs_of_nonpos (by linarith only [h1]), ← sq_abs, ← sinhcR_abs]
  by_cases h0 : v = 0
  · rw [h0, abs_zero, sinhcR, ite_eq_left rfl]; norm_num
  have ha : 0 < |v| := abs_pos.2 h0
  generalize |v| = a at *
  have hb := (abs_le.1 (Mathri.Real.sinh_taylor9 ha.le h)).2
  have p3 : 0 ≤ a ^ 3 := by positivity
  have p5 : a ^ 5 ≤ a ^ 3 := pow_le_pow_of_le_one ha.le h (by norm_num)
  have p7 : a ^ 7 ≤ a ^ 3 := pow_le_pow_of_le_one ha.le h (by norm_num)
  have p9 : a ^ 9 ≤ a ^ 3 := pow_le_pow_of_le_one ha.le h (by norm_num)
  have p11 : a ^ 11 ≤ a ^ 3 := pow_le_pow_of_le_one ha.le h (by norm_num)
  have h2 : Real.sinh a ≤ a + a ^ 3 / 5 := by linarith only [hb, p3, p5, p7, p9, p11]
  have h3 : Real.sinh a / a ≤ 1 + a ^ 2 / 5 := by
    rw [div_le_iff₀ ha]
    refine h2.trans (le_of_eq (by ring))
  rw [sinhcR_of_ne ha.ne']
  linarith only [h3]

/-- `e^x` as `2^k·e^(x - k·log 2)`. -/
theorem exp_shift (k : ℕ) (x : ℝ) : Real.exp x = 2 ^ k * Real.exp (x - k * Real.log 2) := by
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  field_simp

/-- `sinh v / v ≤ C` on `(0, b]`, from `e^b ≤ 2C·b` and `C ≥ 2`. -/
theorem sinhc_le_of_exp {b C v : ℝ} (hb : 1 ≤ b) (hC : 2 ≤ C) (he : Real.exp b ≤ 2 * C * b)
    (h0 : 0 < v) (hv : v ≤ b) : Real.sinh v / v ≤ C := by
  rcases le_or_gt v 1 with h1 | h1
  · have h2 := sinhc_small (by rw [abs_of_pos h0]; exact h1)
    rw [sinhcR_of_ne h0.ne'] at h2
    have h3 := (abs_le.1 h2).1
    have h4 : v ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    linarith only [h3, h4, hC]
  rw [div_le_iff₀ h0]
  have hs : Real.sinh v ≤ Real.exp v / 2 := by
    rw [Real.sinh_eq]; have := Real.exp_pos (-v); linarith only [this]
  have hb1 : 0 < b - 1 := by linarith only [h1, hv]
  have hc := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ b)
    (show 0 ≤ (b - v) / (b - 1) from div_nonneg (by linarith only [hv]) hb1.le)
    (show 0 ≤ (v - 1) / (b - 1) from div_nonneg (by linarith only [h1]) hb1.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at hc
  rw [show (b - v) / (b - 1) * 1 + (v - 1) / (b - 1) * b = v by field_simp; ring] at hc
  have e1 : Real.exp 1 ≤ 2 * C * 1 := by
    have := Real.exp_one_lt_d9; linarith only [this, hC]
  have k1 := mul_le_mul_of_nonneg_left e1
    (show 0 ≤ (b - v) / (b - 1) from div_nonneg (by linarith only [hv]) hb1.le)
  have k2 := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (v - 1) / (b - 1) from div_nonneg (by linarith only [h1]) hb1.le)
  have k3 : (b - v) / (b - 1) * (2 * C * 1) + (v - 1) / (b - 1) * (2 * C * b) = 2 * C * v := by
    field_simp; ring
  linarith only [hs, hc, k1, k2, k3]

/-- `sinh v / v ≥ C` from `b` on, from `e^b ≥ 2C·b + 1`, `C ≥ 1`, `b ≥ 1`. -/
theorem sinhc_ge_of_exp {b C v : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C) (he : 2 * C * b + 1 ≤ Real.exp b)
    (hv : b ≤ v) : C ≤ Real.sinh v / v := by
  have h0 : 0 < v := by linarith only [hb, hv]
  rw [le_div_iff₀ h0]
  have h1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
  have h2 : Real.exp v = Real.exp b * Real.exp (v - b) := by rw [← Real.exp_add]; ring_nf
  have h3 := Real.add_one_le_exp (v - b)
  have h4 : Real.exp b * (v - b + 1) ≤ Real.exp v := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have h5 : (2 * C * b + 1) * (v - b + 1) ≤ Real.exp b * (v - b + 1) :=
    mul_le_mul_of_nonneg_right he (by linarith only [hv])
  have h6 : 0 ≤ (C * (b - 1)) * (v - b) :=
    mul_nonneg (mul_nonneg (by linarith only [hC]) (by linarith only [hb])) (by linarith only [hv])
  have h7 : (2 * C * b + 1) * (v - b + 1) = 2 * C * v + 1 + 2 * ((C * (b - 1)) * (v - b)) + (v - b) := by
    ring
  rw [Real.sinh_eq]
  linarith only [h1, h4, h5, h6, h7, hv]

/-- Taylor's sum of `e^(-r)`. -/
theorem exp_neg_near {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    |Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 - r ^ 5 / 120 + r ^ 6 / 720 -
      r ^ 7 / 5040 + r ^ 8 / 40320)| ≤ r ^ 9 / 326592 := by
  have h := Real.exp_bound (x := -r) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 9)
    (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  have s : ∑ i ∈ range 9, (-r) ^ i / (i.factorial : ℝ) = 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 -
      r ^ 5 / 120 + r ^ 6 / 720 - r ^ 7 / 5040 + r ^ 8 / 40320 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s] at h
  refine h.trans (le_of_eq ?_)
  simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast; ring

/-- Up to `x0 = 0x1.77d5dap6`, `sinh v / v ≤ 2^128·(1 - 2^-19)`. -/
theorem ovf_lo32 {v : ℝ} (h0 : 0 < v) (hv : v ≤ 12315373 / 131072) :
    Real.sinh v / v ≤ 2 ^ 128 * (1 - 1 / 2 ^ 19) := by
  refine sinhc_le_of_exp (by norm_num) (by norm_num) ?_ h0 hv
  obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
  have hL : (Mathri.Real.ln2Lo : ℝ) = 235865763225513294137944142764154484399 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Lo; push_cast; ring
  rw [hL] at l1
  rw [exp_shift 136]
  have h1 : Real.exp (12315373 / 131072 - (136 : ℕ) * Real.log 2) ≤ Real.exp (-(3091771 / 10000000)) := by
    apply Real.exp_le_exp.2; push_cast; norm_num at l1 ⊢; linarith only [l1]
  have h2 := (abs_le.1 (exp_neg_near (r := 3091771 / 10000000) (by norm_num) (by norm_num))).2
  generalize Real.exp (12315373 / 131072 - (136 : ℕ) * Real.log 2) = e1 at h1 ⊢
  generalize Real.exp (-(3091771 / 10000000)) = e2 at h1 h2
  norm_num at h2 ⊢
  linarith only [h1, h2]

/-- From `x1 = 0x1.77d5dcp6` on, `sinh v / v ≥ 2^128`. -/
theorem ovf_hi32 {v : ℝ} (hv : 12315374 / 131072 ≤ v) : 2 ^ 128 ≤ Real.sinh v / v := by
  refine sinhc_ge_of_exp (by norm_num) (by norm_num) ?_ hv
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL : (Mathri.Real.ln2Hi : ℝ) = 235865763225513294137944142764154484401 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Hi; push_cast; ring
  rw [hL] at l2
  rw [exp_shift 136]
  have h1 : Real.exp (-(3091696 / 10000000)) ≤ Real.exp (12315374 / 131072 - (136 : ℕ) * Real.log 2) := by
    apply Real.exp_le_exp.2; push_cast; norm_num at l2 ⊢; linarith only [l2]
  have h2 := (abs_le.1 (exp_neg_near (r := 3091696 / 10000000) (by norm_num) (by norm_num))).1
  generalize Real.exp (12315374 / 131072 - (136 : ℕ) * Real.log 2) = e1 at h1 ⊢
  generalize Real.exp (-(3091696 / 10000000)) = e2 at h1 h2
  norm_num at h2 ⊢
  linarith only [h1, h2]

end Mathri.Sinhc
