/-
The real side of `logaddexpf` near 0: with `s = log(e^M + e^m)` small against `M < 0`, how large `M`,
`m` and `e^m` are (`near_facts`), and `s` from `S = e^s - 1` (`log1p_two`).
-/
module

public import Mathri.Special.Logaddexp.Spec

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

/-- `s = S - S²/2` within `(3/4)|s|³`, `S = e^s - 1`. -/
theorem log1p_two {s : ℝ} (hs : |s| ≤ 1 / 2 ^ 14) :
    |(Real.exp s - 1) - (Real.exp s - 1) ^ 2 / 2 - s| ≤ 3 / 4 * |s| ^ 3 := by
  have h := Real.exp_bound (x := s) (hs.trans (by norm_num)) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp s - 1 - s - s ^ 2 / 2 := ⟨_, rfl⟩
  have h1 : |r| ≤ |s| ^ 3 * (2 / 9) := by
    rw [hr]; refine le_trans (le_of_eq ?_) h; congr 1; ring
  have e : (Real.exp s - 1) - (Real.exp s - 1) ^ 2 / 2 - s =
      r - s ^ 3 / 2 - s * r - (s ^ 2 / 2 + r) ^ 2 / 2 := by rw [hr]; ring
  rw [e]
  have a0 := abs_nonneg s
  set a := |s| with ha
  have a3 : 0 ≤ a ^ 3 := by positivity
  have b1 : |s ^ 3 / 2| ≤ a ^ 3 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have b2 : |s * r| ≤ 1 / 2 ^ 14 * a ^ 3 := by
    rw [abs_mul]
    calc |s| * |r| ≤ 1 / 2 ^ 14 * (a ^ 3 * (2 / 9)) := mul_le_mul hs h1 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 14 * a ^ 3 := by linarith only [a3]
  have b3 : |s ^ 2 / 2 + r| ≤ a ^ 2 := by
    have c1 : |s ^ 2 / 2| = a ^ 2 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have c2 : a ^ 3 ≤ a ^ 2 := by
      have : a ^ 2 * a ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left (hs.trans (by norm_num)) (by positivity)
      linarith only [this]
    have := abs_add_le (s ^ 2 / 2) r
    have : 0 ≤ a ^ 2 := by positivity
    linarith only [‹|s ^ 2 / 2 + r| ≤ _›, c1, c2, h1, this, a3]
  have b4 : |(s ^ 2 / 2 + r) ^ 2 / 2| ≤ 1 / 2 ^ 14 * a ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have c : |s ^ 2 / 2 + r| ^ 2 ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) b3 2
    have d : a * a ^ 3 ≤ 1 / 2 ^ 14 * a ^ 3 := mul_le_mul_of_nonneg_right hs a3
    have : (a ^ 2) ^ 2 = a * a ^ 3 := by ring
    linarith only [c, d, this, a3]
  have t1 := abs_sub (r - s ^ 3 / 2 - s * r) ((s ^ 2 / 2 + r) ^ 2 / 2)
  have t2 := abs_sub (r - s ^ 3 / 2) (s * r)
  have t3 := abs_sub r (s ^ 3 / 2)
  linarith only [t1, t2, t3, b1, b2, b4, h1, a3]

/-- `e^(-t) ≤ 1 - t + t²/2` for `t ≥ 0`. -/
theorem exp_neg_le {t : ℝ} (h : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg h
  have h2 : 0 < Real.exp (-t) := Real.exp_pos _
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 := mul_le_mul_of_nonneg_left h1 h2.le
  have h5 : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith only [sq_nonneg (t - 1)]
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  rw [h3, one_mul] at h6
  have h7 : Real.exp (-t) * (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) =
      Real.exp (-t) + Real.exp (-t) * (t ^ 4 / 4) := by ring
  have h8 : 0 ≤ Real.exp (-t) * (t ^ 4 / 4) := by positivity
  linarith only [h6, h7, h8]

/-- `e^(-n) ≤ 2^-n`. -/
theorem exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ 1 / 2 ^ n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
  have : (2 : ℝ) ^ n ≤ Real.exp n := by
    have := pow_le_pow_left₀ (by norm_num) h2 n
    rwa [← Real.exp_nat_mul, mul_one] at this
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) this

/-- The sizes near 0. -/
theorem near_facts {M m : ℝ} (hM : M < 0) (hm : m ≤ M) (hu : 1 / 2 ^ 149 ≤ -M)
    (hs : |value M m| ≤ -M * (65 / 64) / 2 ^ 14) :
    -M ≤ 694 / 1000 ∧ -151 ≤ m ∧ |Real.exp M + Real.exp m - 1| ≤ 2 * |value M m| ∧
      -M / 2 ≤ Real.exp m ∧ Real.exp m ≤ -M * (1 + 1 / 2 ^ 12) ∧
      Real.exp M + Real.exp m - 1 = Real.exp (value M m) - 1 := by
  have pM := Real.exp_pos M
  have pm := Real.exp_pos m
  have he : Real.exp (value M m) = Real.exp M + Real.exp m := Real.exp_log (by positivity)
  set s := value M m with hsd
  obtain ⟨u, hud⟩ : ∃ u, u = -M := ⟨_, rfl⟩
  rw [← hud] at hs hu ⊢
  have hu0 : 0 < u := by linarith only [hud, hM]
  have h1 : u ≤ 694 / 1000 := by
    have a : s ≤ Real.log 2 + M := by
      rw [hsd, value, Real.log_le_iff_le_exp (by positivity), Real.exp_add,
        Real.exp_log (by norm_num)]
      linarith only [Real.exp_le_exp.2 hm]
    have b := Real.log_two_lt_d9
    have c := neg_abs_le s
    linarith only [a, b, c, hs, hud]
  have hs1 : |s| ≤ 1 := by linarith only [hs, h1]
  have h3 : |Real.exp s - 1| ≤ 2 * |s| := Real.abs_exp_sub_one_le hs1
  have e3 : Real.exp M + Real.exp m - 1 = Real.exp s - 1 := by rw [he]
  obtain ⟨a1, a2⟩ := abs_le.1 h3
  have hMu : M = -u := by rw [hud, neg_neg]
  have b1 := exp_neg_le hu0.le
  have b2 := Real.add_one_le_exp (-u)
  rw [← hMu] at b1 b2
  have hu2 : u ^ 2 ≤ u * (694 / 1000) := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left h1 hu0.le
  have h4 : u / 2 ≤ Real.exp m := by linarith only [a1, e3, b1, hs, hu2, hu0]
  have h5 : Real.exp m ≤ u * (1 + 1 / 2 ^ 12) := by linarith only [a2, e3, b2, hs, hu0, hMu]
  refine ⟨h1, ?_, by rw [e3]; exact h3, h4, h5, e3⟩
  by_contra hc
  have c1 := Real.exp_lt_exp.2 (not_le.1 hc)
  have c2 : Real.exp (-151) ≤ 1 / 2 ^ 151 := exp_neg_nat_le 151
  have c3 : (1 : ℝ) / 2 ^ 151 < 1 / 2 ^ 149 / 2 := by norm_num
  have c4 := (c1.trans_le c2).trans c3
  generalize (1 : ℝ) / 2 ^ 149 = w at hu c4
  linarith only [c4, h4, hu]

/-- The last step: `S` near `S₀ = e^s - 1` gives `S - S²/2` near `s`. -/
theorem log1p_close {s S : ℝ} (hs : |s| ≤ 44 / 1000000)
    (hS : |S - (Real.exp s - 1)| ≤ 3 / 4 / 2 ^ 26 * |s|) :
    |S| ≤ 1 / 2 ^ 12 ∧ |S| ≤ 3 * |s| ∧ |S - S ^ 2 / 2 - s| ≤ 7 / 8 / 2 ^ 26 * |s| := by
  have h1 := log1p_two (hs.trans (by norm_num))
  have h3 : |Real.exp s - 1| ≤ 2 * |s| := Real.abs_exp_sub_one_le (hs.trans (by norm_num))
  set S0 := Real.exp s - 1
  have a0 := abs_nonneg s
  have b1 : |S| ≤ 3 * |s| := by
    have := abs_sub_abs_le_abs_sub S S0
    linarith only [this, hS, h3, a0]
  have b0 : |S| ≤ 1 / 2 ^ 12 := by linarith only [b1, hs, a0]
  refine ⟨b0, b1, ?_⟩
  have e : S - S ^ 2 / 2 - s = (S - S0) * (1 - (S + S0) / 2) + (S0 - S0 ^ 2 / 2 - s) := by ring
  have c1 : |1 - (S + S0) / 2| ≤ 1 + 1 / 2 ^ 12 := by
    have h4 := abs_le.1 b0
    have h5 := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith only [h4.1, h4.2, h5.1, h5.2, hs]
  have c2 : |(S - S0) * (1 - (S + S0) / 2)| ≤ 3 / 4 / 2 ^ 26 * |s| * (1 + 1 / 2 ^ 12) := by
    rw [abs_mul]; exact mul_le_mul hS c1 (abs_nonneg _) (by positivity)
  have c3 : |s| ^ 3 ≤ (44 / 1000000) ^ 2 * |s| := by
    have : |s| ^ 2 ≤ (44 / 1000000) ^ 2 := pow_le_pow_left₀ a0 hs 2
    have := mul_le_mul_of_nonneg_right this a0
    linarith only [this]
  rw [e]
  have t := abs_add_le ((S - S0) * (1 - (S + S0) / 2)) (S0 - S0 ^ 2 / 2 - s)
  linarith only [t, c2, c3, h1, a0]

end Mathri.Special.Logaddexp.F32
