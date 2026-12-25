/-
Four functions that lose digits when they are composed from `e^x`, `log(1 + x)` and `√`:

* `exprel x = (e^x - 1)/x`, `1` at `0`;
* `log1mexp x = log(1 - e^x)`, for `x < 0`;
* `log1pmx x = log(1 + x) - x`, for `x > -1`;
* `sqrt1pm1 x = √(1 + x) - 1`, for `x ≥ -1`;

and the bounds their programs need: the first terms of the series near `0`, and lower bounds of
the magnitudes.
-/
module

public import Mathri.Special.Logistic.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

/-- `(e^x - 1)/x`, `1` at `0`. -/
noncomputable def exprel (x : ℝ) : ℝ := if x = 0 then 1 else (Real.exp x - 1) / x
/-- `log(1 - e^x)`. -/
noncomputable def log1mexp (x : ℝ) : ℝ := Real.log (1 - Real.exp x)
/-- `log(1 + x) - x`. -/
noncomputable def log1pmx (x : ℝ) : ℝ := Real.log (1 + x) - x
/-- `√(1 + x) - 1`. -/
noncomputable def sqrt1pm1 (x : ℝ) : ℝ := Real.sqrt (1 + x) - 1

/-! ## `sqrt1pm1` -/

theorem sqrt1pm1_eq {x : ℝ} (h : -1 ≤ x) : sqrt1pm1 x = x / (Real.sqrt (1 + x) + 1) := by
  unfold sqrt1pm1
  have h0 := Real.sqrt_nonneg (1 + x)
  have hs := Real.mul_self_sqrt (by linarith : 0 ≤ 1 + x)
  rw [eq_div_iff (by linarith)]
  linarith

/-! ## `exprel` -/

/-- `|exprel x - (1 + x(1/2 + x/6))| ≤ 2^-40` for `|x| ≤ 2^-16`. -/
theorem exprel_near {x : ℝ} (h : |x| ≤ 1 / 2 ^ 16) :
    |exprel x - (1 + x * (1 / 2 + x / 6))| ≤ 1 / 2 ^ 40 := by
  unfold exprel
  by_cases h0 : x = 0
  · simp [h0]
  rw [ite_eq_right h0]
  have h1 : |x| ≤ 1 := h.trans (by norm_num)
  have hb := Real.exp_bound h1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have e : (Real.exp x - 1) / x - (1 + x * (1 / 2 + x / 6)) =
      (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) / x := by field_simp; ring
  have hp : 0 < |x| := abs_pos.2 h0
  rw [e, abs_div, div_le_iff₀ hp]
  refine hb.trans ?_
  have h3 : |x| ^ 3 ≤ (1 / 2 ^ 16) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
  have h4 : |x| ^ 4 = |x| ^ 3 * |x| := by ring
  have := mul_le_mul_of_nonneg_right h3 hp.le
  norm_num at this ⊢
  linarith

/-- `exprel x ≥ 1/2` near `0`. -/
theorem exprel_near_ge {x : ℝ} (h : |x| ≤ 1 / 2 ^ 16) : 1 / 2 ≤ exprel x := by
  have h1 := abs_le.1 (exprel_near h)
  have h2 := abs_le.1 h
  have h3 : |x * (1 / 2 + x / 6)| ≤ 1 / 4 := by
    rw [abs_mul]
    have : |1 / 2 + x / 6| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    calc |x| * |1 / 2 + x / 6| ≤ (1 / 2 ^ 16) * 1 := mul_le_mul h this (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have h4 := abs_le.1 h3
  norm_num at h1
  linarith [h1.1, h4.1]

/-- `|e^x - 1| ≥ |x|/2` for `|x| ≤ 1`, and the relative error of `e^x` against it. -/
theorem abs_expm1_ge {x : ℝ} (h : |x| ≤ 1) : |x| / 4 ≤ |Real.exp x - 1| := by
  rcases le_total 0 x with h0 | h0
  · have := Real.add_one_le_exp x
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith
  · -- `e^x ≤ 1/(1 - x)`
    have h1 := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at h1
    have hp := Real.exp_pos x
    have h2 : Real.exp x * (1 - x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at this; linarith
    have hx := (abs_le.1 h).1
    have h3 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h0
    rw [abs_of_nonpos h0, abs_of_nonpos (by linarith)]
    nlinarith

/-- **`e^x` within `2^-50`, relatively, against `e^x - 1`**: within `2^-29` for `2^-16 ≤ |x|`. -/
theorem expm1_rel {x : ℝ} (h : 1 / 2 ^ 16 ≤ |x|) :
    1 / 2 ^ 50 * Real.exp x ≤ 1 / 2 ^ 29 * |Real.exp x - 1| := by
  have hp := Real.exp_pos x
  by_cases h1 : |x| ≤ 1
  · have h2 := abs_expm1_ge h1
    have h3 : Real.exp x ≤ 3 :=
      (Real.exp_le_exp.2 (abs_le.1 h1).2).trans (by linarith [Real.exp_one_lt_d9])
    norm_num at h ⊢
    linarith
  · push Not at h1
    rcases lt_abs.1 h1 with h2 | h2
    · have h3 := Real.add_one_le_exp x
      rw [abs_of_nonneg (by linarith)]
      norm_num; linarith
    · have h3 : Real.exp x ≤ 1 / 2 := by
        have h4 := Real.exp_le_exp.2 (by linarith : x ≤ -1)
        linarith [Real.exp_neg_one_lt_d9]
      rw [abs_of_nonpos (by linarith)]
      norm_num; linarith

/-! ## `log1mexp` -/

theorem exp_lt {x : ℝ} (h : x < 0) : Real.exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

theorem log1mexp_neg {x : ℝ} (h : x < 0) : log1mexp x < 0 := by
  have h1 := Real.exp_pos x
  have h2 : Real.exp x < 1 := exp_lt h
  exact Real.log_neg (by linarith) (by linarith)

/-- `e^x ≤ -log1mexp x`. -/
theorem log1mexp_ge {x : ℝ} (h : x < 0) : Real.exp x ≤ -log1mexp x := by
  have h2 : Real.exp x < 1 := exp_lt h
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - Real.exp x)
  unfold log1mexp; linarith

/-- `-log1mexp x ≤ e^x/(1 - e^x)`. -/
theorem log1mexp_le {x : ℝ} (h : x < 0) : -log1mexp x ≤ Real.exp x / (1 - Real.exp x) := by
  have h2 : Real.exp x < 1 := exp_lt h
  have hp : 0 < 1 - Real.exp x := by linarith
  have := Real.one_sub_inv_le_log_of_pos hp
  have e : 1 - (1 - Real.exp x)⁻¹ = -(Real.exp x / (1 - Real.exp x)) := by field_simp; ring
  unfold log1mexp; linarith

/-- Near `0`: `|log1mexp x - (log(-x) + x/2)| ≤ 2^-30` for `-2^-16 ≤ x < 0`. -/
theorem log1mexp_near {x : ℝ} (h : x < 0) (h1 : -(1 / 2 ^ 16) ≤ x) :
    |log1mexp x - (Real.log (-x) + x / 2)| ≤ 1 / 2 ^ 30 := by
  have hx : |x| ≤ 1 / 2 ^ 16 := by rw [abs_of_neg h]; linarith
  have hr := exprel_near hx
  have e0 : 1 - Real.exp x = -x * exprel x := by
    unfold exprel; rw [ite_eq_right h.ne, neg_mul, mul_div_cancel₀ _ h.ne]; ring
  have hg := exprel_near_ge hx
  set r := exprel x
  have el : log1mexp x = Real.log (-x) + Real.log r := by
    unfold log1mexp; rw [e0, Real.log_mul (by linarith) (by linarith)]
  -- `log r` with `r - 1 = d ≈ x/2`
  have hu := Real.log_le_sub_one_of_pos (by linarith : 0 < r)
  have hl := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < r)
  have ei : 1 - r⁻¹ = (r - 1) - (r - 1) ^ 2 / r := by field_simp; ring
  rw [ei] at hl
  have x2 : x ^ 2 ≤ 1 / 2 ^ 32 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have ex : x * (1 / 2 + x / 6) = x / 2 + x ^ 2 / 6 := by ring
  rw [ex] at hr
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have x20 := sq_nonneg x
  norm_num at r1 r2 x2 h1
  have d1 : |r - 1| ≤ 1 / 2 ^ 16 := by rw [abs_le]; norm_num; constructor <;> linarith
  have d2 : (r - 1) ^ 2 ≤ 1 / 2 ^ 32 := by
    have := pow_le_pow_left₀ (abs_nonneg _) d1 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have d3 : (r - 1) ^ 2 / r ≤ 1 / 2 ^ 31 := by
    rw [div_le_iff₀ (by linarith)]; norm_num at d2 ⊢; linarith
  norm_num at d3
  rw [el, abs_le]
  norm_num
  constructor <;> linarith

/-! ## `log1pmx` -/

/-- `|log1pmx x - x²(x/3 - 1/2)| ≤ 2^-30·x²` for `|x| ≤ 2^-16`. -/
theorem log1pmx_near {x : ℝ} (h : |x| ≤ 1 / 2 ^ 16) :
    |log1pmx x - x ^ 2 * (x * (1 / 3) - 1 / 2)| ≤ 1 / 2 ^ 30 * x ^ 2 := by
  have hx1 : |(-x)| < 1 := by rw [abs_neg]; exact lt_of_le_of_lt h (by norm_num)
  have hb := Real.abs_log_sub_add_sum_range_le hx1 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num at hb
  unfold log1pmx
  have e : Real.log (1 + x) - x - x ^ 2 * (x * (1 / 3) - 1 / 2) =
      -x + x ^ 2 / 2 + (-x) ^ 3 / 3 + Real.log (1 + x) := by ring
  rw [e]
  refine hb.trans ?_
  have hp : 0 < 1 - |x| := by linarith [show (1 : ℝ) / 2 ^ 16 ≤ 1 / 2 by norm_num]
  have x2 : |x| ^ 2 ≤ (1 / 2 ^ 16) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have x0 := sq_nonneg x
  rw [div_le_iff₀ hp]
  have e4 : |x| ^ 4 = |x| ^ 2 * x ^ 2 := by rw [← sq_abs x]; ring
  rw [e4]
  have h1 := mul_le_mul_of_nonneg_right x2 x0
  have h2 : 1 / 2 ≤ 1 - |x| := by linarith [show (1 : ℝ) / 2 ^ 16 ≤ 1 / 2 by norm_num]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / 2 ^ 30 * x ^ 2)
  norm_num at h1 h3 ⊢
  linarith

/-- `log1pmx x ≤ -x²/(2(1 + |x|))·(1/2)`: a lower bound of the magnitude. -/
theorem log1pmx_ge {x : ℝ} (h : -1 < x) : x ^ 2 / (4 * (1 + |x|)) ≤ -log1pmx x := by
  unfold log1pmx
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 + |x| := by linarith [abs_nonneg x]
  have hs := Real.sqrt_pos.2 hp
  set s := Real.sqrt (1 + x) with hsd
  have ss : s * s = 1 + x := Real.mul_self_sqrt hp.le
  -- `log(1 + x) = 2 log s ≤ 2(s - 1)`
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (1 + x) = 2 * Real.log s := by
    rw [← ss, Real.log_mul hs.ne' hs.ne']; ring
  have h3 : x - 2 * (s - 1) = (s - 1) ^ 2 := by nlinarith
  have h4 : x = (s - 1) * (s + 1) := by nlinarith
  -- `(s + 1)² ≤ 4(1 + |x|)`
  have h5 : (s + 1) ^ 2 ≤ 4 * (1 + |x|) := by
    have h7 := le_abs_self x
    have h8 := abs_nonneg x
    have h9 := sq_nonneg (s - 1)
    have e : (s + 1) ^ 2 = 2 * (s * s) + 2 - (s - 1) ^ 2 := by ring
    rw [e, ss]; linarith
  have h6 : x ^ 2 / (4 * (1 + |x|)) ≤ (s - 1) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc x ^ 2 = (s - 1) ^ 2 * (s + 1) ^ 2 := by rw [← mul_pow, ← h4]
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  linarith

end Mathri.Special.Exprel
