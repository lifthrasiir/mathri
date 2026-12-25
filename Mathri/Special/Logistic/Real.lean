/-
The logistic function, its inverse and its integral over `ℝ`, and what the programs need of them:

* `logistic x = 1/(1 + e^(-x))`, `logit x = log (x/(1 - x))`, `log1pexp x = log (1 + e^x)`;
* `logit` by `log(1 + t)` with `t ≥ 0` alone: `log1p((2x - 1)/(1 - x))` from `1/2` on,
  `-log1p((1 - 2x)/x)` below (`logit_hi`, `logit_lo`);
* a relative error of `a ≥ 0` passes to `log(1 + a)` with a factor of at most `1.01`
  (`log1p_rel`);
* the ends: `logistic` near `0` and towards `0` and `1`, `log1pexp` towards `0` and `x`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

/-- The logistic function `1/(1 + e^(-x))`. -/
noncomputable def logistic (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- The logit `log (x/(1 - x))`, the inverse of `logistic`, for `0 < x < 1`. -/
noncomputable def logit (x : ℝ) : ℝ := Real.log (x / (1 - x))

/-- The softplus function `log (1 + e^x)`. -/
noncomputable def log1pexp (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

theorem logistic_pos (x : ℝ) : 0 < logistic x := by
  unfold logistic; have := Real.exp_pos (-x); positivity

theorem logistic_lt_one (x : ℝ) : logistic x < 1 := by
  unfold logistic
  have := Real.exp_pos (-x)
  rw [div_lt_one (by linarith)]; linarith

theorem log1pexp_pos (x : ℝ) : 0 < log1pexp x :=
  Real.log_pos (by have := Real.exp_pos x; linarith)

/-- `logistic x = e^x/(1 + e^x)`. -/
theorem logistic_eq (x : ℝ) : logistic x = Real.exp x / (1 + Real.exp x) := by
  unfold logistic
  have h := Real.exp_pos x
  rw [Real.exp_neg]
  field_simp
  ring

theorem logistic_zero : logistic 0 = 1 / 2 := by unfold logistic; norm_num

theorem logit_half : logit (1 / 2) = 0 := by unfold logit; norm_num

theorem logit_hi {x : ℝ} (h1 : x < 1) :
    logit x = Real.log (1 + (2 * x - 1) / (1 - x)) := by
  unfold logit
  have : (1 : ℝ) - x ≠ 0 := by linarith
  congr 1; field_simp; ring

theorem logit_lo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    logit x = -Real.log (1 + (1 - 2 * x) / x) := by
  unfold logit
  have h : (1 : ℝ) - x ≠ 0 := by linarith
  have h' : x ≠ 0 := h0.ne'
  have e : 1 + (1 - 2 * x) / x = (1 - x) / x := by field_simp; ring
  rw [← Real.log_inv, e, inv_div]

/-- `a/(1 + a) ≤ log(1 + a)` for `a ≥ 0`. -/
theorem div_le_log1p {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) ≤ Real.log (1 + a) := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + a)
  have e : 1 - (1 + a)⁻¹ = a / (1 + a) := by
    have : (1 : ℝ) + a ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- **A relative error of `a ≥ 0` in `log(1 + a)`**, with the factor `κ` that bounds
`a/((1 + a)·log(1 + a))`. -/
theorem log1p_relK {a b d κ : ℝ} (ha : 0 ≤ a) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 1000)
    (h : |b - a| ≤ d * a)
    (hL : a / (1 + a) ≤ κ * Real.log (1 + a)) :
    |Real.log (1 + b) - Real.log (1 + a)| ≤ 101 / 100 * d * (κ * Real.log (1 + a)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hda : d * a ≤ 1 / 1000 * a := mul_le_mul_of_nonneg_right hd ha
  have hb : 0 ≤ b := by linarith
  have pa : 0 < 1 + a := by linarith
  have pb : 0 < 1 + b := by linarith
  have hq : 0 ≤ a / (1 + a) := by positivity
  have hdq : d * (a / (1 + a)) ≤ d * (κ * Real.log (1 + a)) := mul_le_mul_of_nonneg_left hL hd0
  have hdq0 : 0 ≤ d * (a / (1 + a)) := by positivity
  rw [abs_le]
  constructor
  · -- log(1 + a) - log(1 + b) ≤ (a - b)/(1 + b)
    have k := Real.log_le_sub_one_of_pos (div_pos pa pb)
    rw [Real.log_div pa.ne' pb.ne'] at k
    have e : (1 + a) / (1 + b) - 1 = (a - b) / (1 + b) := by field_simp; ring
    rw [e] at k
    have : (a - b) / (1 + b) ≤ 101 / 100 * (d * (a / (1 + a))) := by
      rw [div_le_iff₀ pb]
      have e2 : 101 / 100 * (d * (a / (1 + a))) * (1 + b) =
          d * a * (101 / 100 * (1 + b) / (1 + a)) := by field_simp
      rw [e2]
      have : 1 ≤ 101 / 100 * (1 + b) / (1 + a) := by
        rw [le_div_iff₀ pa]; linarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hd0 ha)
      linarith
    linarith
  · have k := Real.log_le_sub_one_of_pos (div_pos pb pa)
    rw [Real.log_div pb.ne' pa.ne'] at k
    have e : (1 + b) / (1 + a) - 1 = (b - a) / (1 + a) := by field_simp; ring
    rw [e] at k
    have : (b - a) / (1 + a) ≤ d * (a / (1 + a)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 pa.le
    linarith

/-- **A relative error of `a ≥ 0` in `log(1 + a)`.** -/
theorem log1p_rel {a b d : ℝ} (ha : 0 ≤ a) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 1000)
    (h : |b - a| ≤ d * a) :
    |Real.log (1 + b) - Real.log (1 + a)| ≤ 101 / 100 * d * Real.log (1 + a) := by
  have := log1p_relK (κ := 1) ha hd0 hd h (by rw [one_mul]; exact div_le_log1p ha)
  rwa [one_mul] at this

/-- `log(1 + a) ≥ log(1 + c) + 1 - (1 + c)/(1 + a)`. -/
theorem log1p_from {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Real.log (1 + c) + 1 - (1 + c) * (1 / (1 + a)) ≤ Real.log (1 + a) := by
  have pa : 0 < 1 + a := by linarith
  have pc : 0 < 1 + c := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos pa pc)
  rw [Real.log_div pa.ne' pc.ne', inv_div, div_eq_mul_one_div] at h
  linarith

/-- The factor for `a ≥ 1`. -/
theorem kappa_one {a : ℝ} (ha : 1 ≤ a) : a / (1 + a) ≤ 3 / 4 * Real.log (1 + a) := by
  have h := log1p_from (a := a) (c := 1) (by linarith) (by norm_num)
  have hl := Real.log_two_gt_d9
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
  have e : a / (1 + a) = 1 - 1 / (1 + a) := by
    have : (1 : ℝ) + a ≠ 0 := by linarith
    field_simp; ring
  have hs : 1 / (1 + a) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [e]; linarith

/-- The factor for `a ≥ 2`. -/
theorem kappa_two {a : ℝ} (ha : 2 ≤ a) : a / (1 + a) ≤ 5 / 8 * Real.log (1 + a) := by
  have h := log1p_from (a := a) (c := 2) (by linarith) (by norm_num)
  have hl := Real.log_two_gt_d9
  -- `2·log 3 = 3·log 2 + log (9/8)`
  have h9 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow] at h9
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at h
  norm_num at h9
  have e : a / (1 + a) = 1 - 1 / (1 + a) := by
    have : (1 : ℝ) + a ≠ 0 := by linarith
    field_simp; ring
  have hs : 1 / (1 + a) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [e]; linarith

/-- `log(1 + a)` between `a/2` (`a ≤ 1`) or `log 2 > 1/2` and `a`. -/
theorem log1p_le {a : ℝ} (ha : 0 ≤ a) : Real.log (1 + a) ≤ a := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + a); linarith

theorem log1p_ge {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) : a / 2 ≤ Real.log (1 + a) := by
  refine le_trans ?_ (div_le_log1p ha)
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) ha

/-! ## `e^x` against powers of two -/

/-- `e^x ≤ 2^(-n)` when `x ≤ -(7/10)·n`. -/
theorem exp_le_two_pow {x : ℝ} (n : ℕ) (h : x ≤ -(7 / 10 * n)) : Real.exp x ≤ 1 / 2 ^ n := by
  have hl : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (2 ^ n)⁻¹), Real.exp_le_exp, Real.log_inv,
    Real.log_pow]
  have : (n : ℝ) * Real.log 2 ≤ n * (7 / 10) := mul_le_mul_of_nonneg_left hl.le (by positivity)
  linarith

/-- `2^(-n) ≤ e^x` when `-(69/100)·n ≤ x`. -/
theorem two_pow_le_exp {x : ℝ} (n : ℕ) (h : -(69 / 100 * n) ≤ x) : 1 / 2 ^ n ≤ Real.exp x := by
  have hl : 69 / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (2 ^ n)⁻¹), Real.exp_le_exp, Real.log_inv,
    Real.log_pow]
  have : (n : ℝ) * (69 / 100) ≤ n * Real.log 2 := mul_le_mul_of_nonneg_left hl.le (by positivity)
  linarith

/-- `e^x ≤ 2^n` when `x ≤ (69/100)·n`. -/
theorem exp_le_two_pow' {x : ℝ} (n : ℕ) (h : x ≤ 69 / 100 * n) : Real.exp x ≤ 2 ^ n := by
  have h1 := two_pow_le_exp (x := -x) n (by linarith)
  rw [Real.exp_neg, one_div] at h1
  exact (inv_le_inv₀ (by positivity) (Real.exp_pos x)).1 h1

/-! ## The ends of `logistic` -/

/-- `logistic x < e^x`. -/
theorem logistic_lt_exp (x : ℝ) : logistic x < Real.exp x := by
  rw [logistic_eq]
  have h := Real.exp_pos x
  rw [div_lt_iff₀ (by linarith)]
  have := mul_pos h h
  linarith

/-- `1 - e^(-x) < logistic x`. -/
theorem one_sub_lt_logistic (x : ℝ) : 1 - Real.exp (-x) < logistic x := by
  unfold logistic
  have h := Real.exp_pos (-x)
  rw [lt_div_iff₀ (by linarith)]
  have := mul_pos h h
  linarith

/-- `e^x·(1 - e^x) ≤ logistic x`. -/
theorem logistic_ge_exp (x : ℝ) : Real.exp x - Real.exp x * Real.exp x ≤ logistic x := by
  rw [logistic_eq]
  have h := Real.exp_pos x
  rw [le_div_iff₀ (by linarith)]
  have := mul_pos (mul_pos h h) h
  nlinarith only [this]

theorem logistic_neg (x : ℝ) : logistic (-x) = 1 - logistic x := by
  rw [logistic_eq x]
  unfold logistic
  rw [neg_neg]
  have h := Real.exp_pos x
  field_simp; ring

/-- **Near `0`**: `1/2 + x/4 - x³/32 < logistic x < 1/2 + x/4` for `0 < x ≤ 1/4`. -/
theorem logistic_near {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4) :
    1 / 2 + x / 4 - x ^ 3 / 32 < logistic x ∧ logistic x < 1 / 2 + x / 4 := by
  -- with `t = e^x`: `logistic x - 1/2 = (t - 1)/(2(t + 1))`
  have hb := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_pos h0]; linarith)
  have h3 := Real.exp_bound' h0.le (by linarith : x ≤ 1) (n := 3) (by norm_num)
  have h4 := Real.sum_le_exp_of_nonneg h0.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3 h4
  norm_num at h3 h4
  rw [logistic_eq]
  have ht := Real.exp_pos x
  set t := Real.exp x
  have x2 := pow_pos h0 2
  have x3 := pow_pos h0 3
  have x4 := pow_pos h0 4
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    -- t(1/2 - x/4 + x³/32) > 1/2 + x/4 - x³/32
    have hc : 0 < 1 / 2 - x / 4 + x ^ 3 / 32 := by linarith
    have := mul_le_mul_of_nonneg_right h4 hc.le
    nlinarith only [this, x2, x3, x4, h0, h1, mul_pos x3 h0, mul_pos x3 x3, mul_pos x2 x3,
      mul_nonneg x3.le (sub_nonneg.2 h1), mul_nonneg x4.le (sub_nonneg.2 h1)]
  · rw [div_lt_iff₀ (by linarith)]
    have hc : 0 < 1 / 2 - x / 4 := by linarith
    have := mul_le_mul_of_nonneg_right h3 hc.le
    nlinarith only [this, x2, x3, x4, h0, h1, mul_nonneg x3.le (sub_nonneg.2 h1)]

/-! ## The ends of `log1pexp` -/

theorem log1pexp_lt_exp (x : ℝ) : log1pexp x < Real.exp x := by
  unfold log1pexp
  have h := Real.exp_pos x
  have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Real.exp x) (by linarith)
  linarith

/-- `e^x - e^x·e^x ≤ log1pexp x`. -/
theorem log1pexp_ge_exp (x : ℝ) : Real.exp x - Real.exp x * Real.exp x ≤ log1pexp x := by
  refine (logistic_ge_exp x).trans ?_
  rw [logistic_eq]
  exact div_le_log1p (Real.exp_pos x).le

/-- `x < log1pexp x < x + e^(-x)`. -/
theorem log1pexp_sub (x : ℝ) : x < log1pexp x ∧ log1pexp x < x + Real.exp (-x) := by
  have e : log1pexp x = x + log1pexp (-x) := by
    unfold log1pexp
    have h := Real.exp_pos x
    have h' := Real.exp_pos (-x)
    have : 1 + Real.exp x = Real.exp x * (1 + Real.exp (-x)) := by
      rw [mul_add, ← Real.exp_add]; simp; ring
    rw [this, Real.log_mul h.ne' (by linarith), Real.log_exp]
  have h1 := log1pexp_pos (-x)
  have h2 := log1pexp_lt_exp (-x)
  constructor <;> linarith

end Mathri.Special.Logistic
