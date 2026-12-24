/-
The quintic of the fast paths of the binary64 correctly rounded logarithms against
`G(v) = (log(1 + v) - v)/L`: checked by `interval` against the series of `log(1 + v)/L` from degree
`2` to `10`, through the Horner sum of the coefficient differences, on `|v| ≤ 23/4000` (`lfPoly_of`).
-/
module

public import Mathri.Log.F64.CR.FastErr
public import Mathri.Log2.P1.Poly
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log

open Mathri.Log2

set_option exponentiation.threshold 2000

/-- The rest of `log_b (1 + v)` after `v/L`. -/
noncomputable def lfG (L v : ℝ) : ℝ := (Real.log (1 + v) - v) / L

/-- **The approximation**, from the check of the coefficient differences. -/
theorem lfPoly_of {L : ℝ} (hL : 69 / 100 ≤ L) {p0 p1 p2 p3 p4 p5 : ℚ} {φ0 φ : ℝ}
    (h : ∀ v ∈ Set.Icc (-(23 / 4000) : ℝ) (23 / 4000),
      |hornR (subCoefs [(p0 : ℝ), p1, p2, p3, p4, p5] (logCoefs L 1 9)) v| ≤ φ0 / 2 ^ 53)
    (hφ : φ0 + 1 / 1000 ≤ φ) (v : ℝ) (hv : |v| ≤ 23 / 4000) :
    |v * v * quintR p0 p1 p2 p3 p4 p5 v - lfG L v| ≤ φ / 2 ^ 53 * (v * v) := by
  have hL0 : 0 < L := by linarith only [hL]
  have h1 := h v (abs_le.1 hv)
  rw [hornR_subCoefs] at h1
  have hS := hornR_logCoefs L v 9 1
  have hT := Mathri.Real.log_one_add_taylor (hv.trans_lt (by norm_num)) 10
  rw [Finset.sum_range_succ'] at hT
  have hW : 0 ≤ v * v := mul_self_nonneg v
  have eq : hornR [(p0 : ℝ), p1, p2, p3, p4, p5] v = quintR p0 p1 p2 p3 p4 p5 v := by
    simp only [hornR, quintR]; ring
  rw [eq] at h1
  set H := hornR (logCoefs L 1 9) v
  -- the series after its first term
  have e1 : v * v * H * L = ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ (i + 1) * v ^ (i + 1 + 1) /
      ((i + 1 : ℕ) + 1) := by
    have h2 : v * v * H = v ^ (1 + 1) * H := by ring
    rw [h2, hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ((i : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h4 : (1 : ℝ) + i + 1 ≠ 0 := by positivity
    push_cast
    rw [show 1 + i = i + 1 by ring]
    field_simp
    ring
  rw [← e1] at hT
  have hR : |v| ^ (10 + 1) / (1 - |v|) ≤ 69 / 100 * (1 / 1000 / 2 ^ 53) * (v * v) := by
    have h0 := abs_nonneg v
    have h2 : (1 : ℝ) - 23 / 4000 ≤ 1 - |v| := by linarith only [hv]
    have h3 : |v| ^ 9 ≤ (23 / 4000) ^ 9 := pow_le_pow_left₀ h0 hv 9
    rw [div_le_iff₀ (by linarith only [h2])]
    have e : |v| ^ (10 + 1) = |v| ^ 9 * (v * v) := by rw [← abs_mul_abs_self v]; ring
    rw [e]
    have h4 := mul_le_mul_of_nonneg_right h3 hW
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num :
      (0 : ℝ) ≤ 69 / 100 * (1 / 1000 / 2 ^ 53)) hW)
    have h6 := mul_le_mul_of_nonneg_right (by norm_num : ((23 : ℝ) / 4000) ^ 9 ≤
      69 / 100 * (1 / 1000 / 2 ^ 53) * (1 - 23 / 4000)) hW
    linarith only [h4, h5, h6]
  have hG : |v * v * H - lfG L v| ≤ 1 / 1000 / 2 ^ 53 * (v * v) := by
    have e : v * v * H - lfG L v = -((Real.log (1 + v) - (v * v * H * L + v)) / L) := by
      rw [lfG]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have hT' : |Real.log (1 + v) - (v * v * H * L + v)| ≤ |v| ^ (10 + 1) / (1 - |v|) := by
      convert hT using 3; norm_num
    have h2 := mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 / 1000 / 2 ^ 53) hW)
    linarith only [hT', hR, h2]
  have e : v * v * quintR p0 p1 p2 p3 p4 p5 v - lfG L v =
      v * v * (quintR p0 p1 p2 p3 p4 p5 v - H) + (v * v * H - lfG L v) := by ring
  rw [e]
  have a1 := abs_add_le (v * v * (quintR p0 p1 p2 p3 p4 p5 v - H)) (v * v * H - lfG L v)
  rw [abs_mul, abs_of_nonneg hW] at a1
  have m1 := mul_le_mul_of_nonneg_left h1 hW
  have m2 := mul_le_mul_of_nonneg_right hφ hW
  linarith only [a1, m1, m2, hG]

end Mathri.Log
