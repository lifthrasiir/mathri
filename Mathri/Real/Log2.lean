/-
Facts about `log2 x = logb 2 x` used by the base-2 logarithms: the series of `log (1 + w)` with
its remainder (Mathlib's `abs_log_sub_add_sum_range_le`), elementary bounds of `log`, and the
rational enclosures of `log q` (FloatLib's `logSeries`), which the kernel evaluates to check tables.
-/
module

public import Mathri.Real.Exp2
public import FloatLib.Numerics.Enclosure.Elementary.Proof
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Real

/-- `log2 x = log x / log 2`. -/
theorem logb2_eq (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `log2 (2^k·z) = k + log2 z`. -/
theorem logb2_mul_zpow {z : ℝ} (hz : 0 < z) (k : ℤ) :
    Real.logb 2 ((2 : ℝ) ^ k * z) = k + Real.logb 2 z := by
  rw [Real.logb_mul (zpow_ne_zero k (by norm_num)) hz.ne', ← Real.rpow_intCast, Real.logb_rpow
    (by norm_num) (by norm_num)]

/-- The series of `log (1 + w)` to degree `n`, with its remainder. -/
theorem log_one_add_taylor {w : ℝ} (hw : |w| < 1) (n : ℕ) :
    |Real.log (1 + w) - ∑ i ∈ Finset.range n, (-1) ^ i * w ^ (i + 1) / (i + 1)| ≤
      |w| ^ (n + 1) / (1 - |w|) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -w) (by rwa [abs_neg]) n
  rw [abs_neg, sub_neg_eq_add, add_comm 1 w] at h
  have e : Real.log (1 + w) - ∑ i ∈ Finset.range n, (-1) ^ i * w ^ (i + 1) / (i + 1) =
      (∑ i ∈ Finset.range n, (-w) ^ (i + 1) / (i + 1)) + Real.log (w + 1) := by
    rw [add_comm 1 w, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow, pow_succ]; ring
  rw [e]; exact h

/-- The series of `log (1 + w)` to degree 7. -/
theorem log_one_add_taylor7 {w : ℝ} (hw : |w| < 1) :
    |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7)| ≤
      |w| ^ 8 / (1 - |w|) := by
  have h := log_one_add_taylor hw 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 3; ring

/-- `log x` against `x - 1`, from both sides. -/
theorem log_bounds {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x ∧ Real.log x ≤ x - 1 :=
  ⟨by rw [one_div]; exact Real.one_sub_inv_le_log_of_pos hx, Real.log_le_sub_one_of_pos hx⟩

/-- FloatLib's rational enclosure of `log q`. -/
theorem log_mem_logSeries (q : ℚ) (hq : 0 < q) (d : ℕ) :
    ((FloatLib.Numerics.Enclosure.logSeries q d).lo : ℝ) ≤ Real.log q ∧
      Real.log q ≤ (FloatLib.Numerics.Enclosure.logSeries q d).hi :=
  FloatLib.Numerics.Enclosure.contains_logSeries q d hq

/-- `log x = log2 x · log 2`. -/
theorem log_eq_logb2 (X : ℝ) : Real.log X = Real.logb 2 X * Real.log 2 := by
  rw [logb2_eq, div_mul_cancel₀ _ log2_pos.ne']

theorem log2_lt : Real.log 2 < 6932 / 10000 := by
  have := ln2_mem.2
  have h : (ln2Hi : ℝ) < 6932 / 10000 := by unfold ln2Hi; norm_num
  linarith

theorem log2_gt : 6931 / 10000 < Real.log 2 := by
  have := ln2_mem.1
  have h : (6931 / 10000 : ℝ) < ln2Lo := by unfold ln2Lo; norm_num
  linarith

/-- `|log2 (1 + w)| ≤ 1.449·|w|` for `|w| ≤ 1/256`. -/
theorem abs_logb2_one_add_le {w : ℝ} (hw : |w| ≤ 1 / 256) :
    |Real.logb 2 (1 + w)| ≤ 1449 / 1000 * |w| := by
  have hL := log2_gt
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have h0 : 0 < 1 + w := by linarith
  obtain ⟨lo, hi⟩ := log_bounds h0
  have hlog : |Real.log (1 + w)| ≤ 256 / 255 * |w| := by
    rw [abs_le]
    have e : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
    rw [e] at lo
    constructor
    · rcases le_or_gt 0 w with h | h
      · have : 0 ≤ w / (1 + w) := div_nonneg h h0.le
        rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]
        have : w / (1 + w) ≥ 256 / 255 * w := by
          rw [ge_iff_le, le_div_iff₀ h0]; nlinarith
        linarith
    · rcases le_or_gt 0 w with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
  rw [logb2_eq, abs_div, abs_of_pos log2_pos, div_le_iff₀ log2_pos]
  have : 0 ≤ |w| := abs_nonneg w
  nlinarith

/-- Near `1`: `|log2 z| ≥ 1.39·|z - 1|` for `0 < z ≤ 33/32`. -/
theorem logb2_near {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 33 / 32) :
    139 / 100 * |z - 1| ≤ |Real.logb 2 z| := by
  have hL := log2_lt
  have hL0 := log2_pos
  obtain ⟨lo, hi⟩ := log_bounds hz0
  rw [logb2_eq, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
  rcases le_or_gt 1 z with h | h
  · have e : 1 - 1 / z = (z - 1) / z := by field_simp
    rw [e] at lo
    have h1 : (z - 1) * (32 / 33) ≤ (z - 1) / z := by
      rw [le_div_iff₀ hz0]; nlinarith
    have hl0 : 0 ≤ Real.log z := Real.log_nonneg h
    rw [abs_of_nonneg (by linarith : 0 ≤ z - 1), abs_of_nonneg hl0]
    nlinarith
  · have hl0 : Real.log z < 0 := Real.log_neg hz0 h
    rw [abs_of_neg (by linarith : z - 1 < 0), abs_of_neg hl0]
    nlinarith

/-- Away from `1`: `|log2 x| ≥ 1/32` when `|x - 1| ≥ 1/32`. -/
theorem logb2_far {x : ℝ} (hx0 : 0 < x) (h : 1 / 32 ≤ |x - 1|) : 1 / 32 ≤ |Real.logb 2 x| := by
  have hL := log2_lt
  have hL0 := log2_pos
  obtain ⟨lo, hi⟩ := log_bounds hx0
  rw [logb2_eq, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
  rcases le_or_gt 1 x with h1 | h1
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - 1)] at h
    have h2 : 1 / 33 ≤ 1 - 1 / x := by
      rw [le_sub_comm, div_le_iff₀ hx0]; nlinarith
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    nlinarith
  · rw [abs_of_neg (by linarith : x - 1 < 0)] at h
    rw [abs_of_neg (Real.log_neg hx0 h1)]
    nlinarith

end Mathri.Real
