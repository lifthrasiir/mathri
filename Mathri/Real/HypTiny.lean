/-
`sinh`, `cosh` and `tanh` near zero, for the tiny paths of the interval versions: for
`0 < t < 2^-12`, `t < sinh t ≤ t + t³/2`, `t - t³/2 ≤ tanh t < t`, and `1 < cosh t < 1 + 2^-23`;
and their inverses, `t - t³/2 ≤ arsinh t < t` and `t < artanh t ≤ t + t³/2`.
-/
module

public import Mathri.Real.Sinh
public import Mathri.Real.Tanh
public import FloatLib.Numerics.Exact.Hyperbolic.Proof

@[expose] public section

namespace Mathri.Real

open Finset

/-- `cosh a` within `5a⁴/96` of `1 + a²/2` on `[0, 1]`. -/
private theorem cosh_taylor2 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.cosh a - (1 + a ^ 2 / 2)| ≤ 5 * a ^ 4 / 96 := by
  have e1 := Real.exp_bound (x := a) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  have e2 := Real.exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 4)
    (by norm_num)
  have s1 : ∑ i ∈ range 4, a ^ i / (i.factorial : ℝ) = 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  have s2 : ∑ i ∈ range 4, (-a) ^ i / (i.factorial : ℝ) = 1 - a + a ^ 2 / 2 - a ^ 3 / 6 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s1] at e1
  rw [s2, abs_neg] at e2
  rw [abs_of_nonneg h0] at e1 e2
  have hr : a ^ 4 * ((Nat.succ 4 : ℕ) / ((Nat.factorial 4 : ℕ) * (4 : ℕ)) : ℝ) = 5 * a ^ 4 / 96 := by
    simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast; ring
  rw [hr] at e1 e2
  rw [Real.cosh_eq]
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [abs_le]; constructor <;> linarith

/-- `t < sinh t ≤ t + t³/2` for `0 < t < 2^-12`. -/
theorem sinh_tiny {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) :
    t < Real.sinh t ∧ Real.sinh t ≤ t + t ^ 3 / 2 := by
  have e' := abs_le.1 (sinh_taylor9 h0.le (by linarith only [h1]))
  have e := e'.2
  have h3 : 0 < t ^ 3 := by positivity
  have ht2 : t ^ 2 ≤ 1 := by nlinarith only [h0, h1]
  -- every term past `t³/6` is at most `t³` times a small factor
  have p5 : t ^ 5 ≤ t ^ 3 := by
    have : t ^ 5 = t ^ 3 * t ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right h3.le ht2
  have p7 : t ^ 7 ≤ t ^ 3 := by
    have : t ^ 7 = t ^ 5 * t ^ 2 := by ring
    rw [this]; exact (mul_le_of_le_one_right (by positivity) ht2).trans p5
  have p9 : t ^ 9 ≤ t ^ 3 := by
    have : t ^ 9 = t ^ 7 * t ^ 2 := by ring
    rw [this]; exact (mul_le_of_le_one_right (by positivity) ht2).trans p7
  have p11 : t ^ 11 ≤ t ^ 3 := by
    have : t ^ 11 = t ^ 9 * t ^ 2 := by ring
    rw [this]; exact (mul_le_of_le_one_right (by positivity) ht2).trans p9
  have p11' : t ^ 11 / 2 ^ 25 < t ^ 3 / 6 := by linarith only [p11, h3]
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t ^ 5 / 120 + t ^ 7 / 5040 + t ^ 9 / 362880 := by positivity
    linarith only [e'.1, p11', this]
  · linarith only [e, p5, p7, p9, p11, h3]

/-- `t - t³/2 ≤ tanh t < t` for `0 < t < 2^-12`. -/
theorem tanh_tiny_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) :
    t - t ^ 3 / 2 ≤ Real.tanh t ∧ Real.tanh t < t := by
  constructor
  · have := (abs_le.1 (Mathri.Sinh.tanh_tiny_nonneg h0.le (by linarith only [h1]))).1
    linarith only [this]
  · have hs := (abs_le.1 (sinh_taylor9 h0.le (by linarith only [h1]))).2
    have hc := (abs_le.1 (cosh_taylor2 h0.le (by linarith only [h1]))).1
    have h3 : 0 < t ^ 3 := by positivity
    have ht2 : t ^ 2 ≤ 1 / 2 ^ 24 := by nlinarith only [h0, h1]
    have p5 : t ^ 5 ≤ t ^ 3 / 2 ^ 24 := by
      have : t ^ 5 = t ^ 3 * t ^ 2 := by ring
      rw [this]; nlinarith only [h3, ht2]
    have p7 : t ^ 7 ≤ t ^ 3 / 2 ^ 24 := by
      have : t ^ 7 = t ^ 5 * t ^ 2 := by ring
      have : t ^ 5 * t ^ 2 ≤ t ^ 5 := mul_le_of_le_one_right (by positivity) (by linarith only [ht2])
      linarith
    have p9 : t ^ 9 ≤ t ^ 3 / 2 ^ 24 := by
      have : t ^ 9 = t ^ 7 * t ^ 2 := by ring
      have : t ^ 7 * t ^ 2 ≤ t ^ 7 := mul_le_of_le_one_right (by positivity) (by linarith only [ht2])
      linarith
    have p11 : t ^ 11 ≤ t ^ 3 / 2 ^ 24 := by
      have : t ^ 11 = t ^ 9 * t ^ 2 := by ring
      have : t ^ 9 * t ^ 2 ≤ t ^ 9 := mul_le_of_le_one_right (by positivity) (by linarith only [ht2])
      linarith
    -- `t·cosh t ≥ t + t³/2 - 5t⁵/96 > sinh t`
    have htc : t * (1 + t ^ 2 / 2 - 5 * t ^ 4 / 96) ≤ t * Real.cosh t :=
      mul_le_mul_of_nonneg_left (by linarith only [hc]) h0.le
    have e : t * (1 + t ^ 2 / 2 - 5 * t ^ 4 / 96) = t + t ^ 3 / 2 - 5 * t ^ 5 / 96 := by ring
    have hlt : Real.sinh t < t * Real.cosh t := by
      linarith only [hs, htc, e, p5, p7, p9, p11, h3]
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos t)]
    exact hlt

/-- `1 < cosh t < 1 + 2^-23` for `0 < |t| < 2^-12`. -/
theorem cosh_tiny {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < 1 / 4096) :
    1 < Real.cosh t ∧ Real.cosh t < 1 + 1 / 2 ^ 23 := by
  rw [← Real.cosh_abs]
  have ha := abs_pos.2 h0
  have hc := abs_le.1 (cosh_taylor2 ha.le (by linarith only [h1]))
  have ht2 : |t| ^ 2 < 1 / 2 ^ 24 := by nlinarith only [ha, h1]
  have hp2 : 0 < |t| ^ 2 := by positivity
  have ht4 : |t| ^ 4 ≤ |t| ^ 2 / 2 ^ 24 := by
    have : |t| ^ 4 = |t| ^ 2 * |t| ^ 2 := by ring
    rw [this]; nlinarith only [hp2, ht2]
  constructor <;> linarith only [hc.1, hc.2, ht2, ht4, hp2]

/-- `s + s³/6 ≤ sinh s` for `0 ≤ s ≤ 1`. -/
private theorem sinh_ge3 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : s + s ^ 3 / 6 ≤ Real.sinh s := by
  have e := (abs_le.1 (sinh_taylor9 h0 h1)).1
  have ht2 : s ^ 2 ≤ 1 := by nlinarith only [h0, h1]
  have h5 : 0 ≤ s ^ 5 := by positivity
  have p : s ^ 11 ≤ s ^ 5 := by
    have : s ^ 11 = s ^ 5 * (s ^ 2) ^ 3 := by ring
    rw [this]; exact mul_le_of_le_one_right h5 (pow_le_one₀ (by positivity) ht2)
  have : 0 ≤ s ^ 7 / 5040 + s ^ 9 / 362880 := by positivity
  linarith only [e, p, h5, this]

/-- `s - s³/3 < tanh s` for `0 < s ≤ 1/2`. -/
private theorem tanh_gt3 {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 2) : s - s ^ 3 / 3 < Real.tanh s := by
  have hs := sinh_ge3 h0.le (by linarith only [h1])
  have hc := (abs_le.1 (cosh_taylor2 h0.le (by linarith only [h1]))).2
  have hq : s ^ 3 ≤ s / 4 := by
    have e3 : s ^ 3 = s * s ^ 2 := by ring
    have : s ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
    rw [e3]; nlinarith only [h0, this]
  have h3 : 0 < s - s ^ 3 / 3 := by linarith only [hq, h0]
  have hp : (s - s ^ 3 / 3) * Real.cosh s ≤ (s - s ^ 3 / 3) * (1 + s ^ 2 / 2 + 5 * s ^ 4 / 96) :=
    mul_le_mul_of_nonneg_left (by linarith only [hc]) h3.le
  have e : (s - s ^ 3 / 3) * (1 + s ^ 2 / 2 + 5 * s ^ 4 / 96) =
      s + s ^ 3 / 6 - (11 / 96 * s ^ 5 + 5 / 288 * s ^ 7) := by ring
  have h57 : 0 < 11 / 96 * s ^ 5 + 5 / 288 * s ^ 7 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos s)]
  linarith only [hp, e, h57, hs]

/-- `t - t³/2 ≤ arsinh t < t` for `0 < t < 2^-12`. -/
theorem arsinh_tiny {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) :
    t - t ^ 3 / 2 ≤ Real.arsinh t ∧ Real.arsinh t < t := by
  have h3 : 0 < t ^ 3 := by positivity
  have ht2 : t ^ 2 < 1 := by nlinarith only [h0, h1]
  have hs0 : 0 < t - t ^ 3 / 2 := by nlinarith only [h0, ht2]
  constructor
  · have := (sinh_tiny hs0 (by linarith only [h1, h3])).2
    have hc : (t - t ^ 3 / 2) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs0.le (by linarith only [h3]) 3
    have hle := Real.arsinh_le_arsinh.2 (show Real.sinh (t - t ^ 3 / 2) ≤ t by
      linarith only [this, hc])
    rwa [Real.arsinh_sinh] at hle
  · have hlt := Real.arsinh_lt_arsinh.2 (sinh_tiny h0 h1).1
    rwa [Real.arsinh_sinh] at hlt

/-- `t < artanh t ≤ t + t³/2` for `0 < t < 2^-12`. -/
theorem artanh_tiny {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) :
    t < Real.artanh t ∧ Real.artanh t ≤ t + t ^ 3 / 2 := by
  have h3 : 0 < t ^ 3 := by positivity
  have ht1 : t < 1 := by linarith only [h1]
  constructor
  · have hlt := Real.artanh_lt_artanh (Real.neg_one_lt_tanh t) ht1 (tanh_tiny_pos h0 h1).2
    rwa [Real.artanh_tanh] at hlt
  · set s := t + t ^ 3 / 2 with hsd
    have hs0 : 0 < s := by positivity
    have hc1 : t ^ 3 ≤ t := by
      have e3 : t ^ 3 = t * t ^ 2 := by ring
      have : t ^ 2 ≤ 1 := by nlinarith only [h0, h1]
      rw [e3]; exact mul_le_of_le_one_right h0.le this
    have hs1 : s ≤ 1 / 2 := by linarith only [hsd, hc1, h1]
    -- `s³ ≤ (3/2)·t³`, so `s - s³/3 ≥ t`
    have hst : s ≤ t * (1 + 1 / 2 ^ 24) := by
      have : t ^ 3 / 2 ≤ t / 2 ^ 24 := by
        have : t ^ 3 = t * t ^ 2 := by ring
        have h2 : t ^ 2 ≤ 1 / 2 ^ 23 := by nlinarith only [h0, h1]
        rw [this]
        have := mul_le_mul_of_nonneg_left h2 h0.le
        linarith only [this]
      linarith only [this, hsd]
    have hc3 : s ^ 3 ≤ (t * (1 + 1 / 2 ^ 24)) ^ 3 := pow_le_pow_left₀ hs0.le hst 3
    have e : (t * (1 + 1 / 2 ^ 24)) ^ 3 = t ^ 3 * (1 + 1 / 2 ^ 24) ^ 3 := by ring
    have hk : (1 + 1 / 2 ^ 24 : ℝ) ^ 3 ≤ 3 / 2 := by norm_num
    have hk' : t ^ 3 * (1 + 1 / 2 ^ 24) ^ 3 ≤ t ^ 3 * (3 / 2) := mul_le_mul_of_nonneg_left hk h3.le
    have ht := tanh_gt3 hs0 hs1
    have hlt : t < Real.tanh s := by linarith only [ht, hc3, e, hk', hsd]
    have hlt' := Real.artanh_lt_artanh (by linarith only [h0]) (Real.tanh_lt_one s) hlt
    rw [Real.artanh_tanh] at hlt'
    exact hlt'.le

end Mathri.Real
