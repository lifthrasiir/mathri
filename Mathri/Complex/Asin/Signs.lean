/-
The parts of `arcsin z` and `arccos z` as magnitudes with the signs of the parts of `z`, and where
they are 0.
-/
module

public import Mathri.Complex.Asin.Spec

@[expose] public section

namespace Mathri.Complex.Asin

open Mathri.Real (atan2R)

theorem atan2R_zero_left {s : ℝ} (hs : 0 ≤ s) : atan2R 0 s = 0 := by
  unfold atan2R
  rcases hs.lt_or_eq with h | h
  · rw [ite_eq_left h, zero_div, Real.arctan_zero]
  · rw [← h]; simp

theorem atan2R_neg_left {r s : ℝ} (hs : 0 ≤ s) : atan2R (-r) s = -atan2R r s := by
  unfold atan2R
  rcases hs.lt_or_eq with h | h
  · rw [ite_eq_left h, ite_eq_left h, neg_div, Real.arctan_neg]
  · rw [← h]
    simp only [lt_irrefl, ite_false, neg_pos]
    rcases lt_trichotomy r 0 with k | k | k
    · rw [ite_eq_left k, ite_eq_right (by linarith), ite_eq_left k, neg_neg]
    · rw [k]; simp
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left k]

theorem atan2R_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ atan2R r s := by
  unfold atan2R
  rcases hs.lt_or_eq with h | h
  · rw [ite_eq_left h]; exact Real.arctan_nonneg.2 (div_nonneg hr h.le)
  · rw [← h]
    simp only [lt_irrefl, ite_false]
    split_ifs with k k'
    · exact (half_pos Real.pi_pos).le
    · exact absurd hr (not_le.2 k')
    · exact le_rfl

/-- `atan2` of a magnitude with a sign. -/
theorem atan2R_sgn {r s : ℝ} {neg : Bool} (hs : 0 ≤ s) (n1 : 0 < r → neg = false)
    (n2 : r < 0 → neg = true) : atan2R r s = if neg then -atan2R |r| s else atan2R |r| s := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [n2 h, ite_eq_left rfl, abs_of_neg h, atan2R_neg_left hs, neg_neg]
  · rw [h, abs_zero, atan2R_zero_left hs]; simp
  · rw [n1 h, ite_eq_right (by decide), abs_of_pos h]

/-- `arcsin z` on the side that the sign of a zero `y` says. -/
theorem casin_side {x y : ℝ} {nx ny : Bool} (a1 : 0 < x → nx = false) (a2 : x < 0 → nx = true)
    (b1 : 0 < y → ny = false) (b2 : y < 0 → ny = true) :
    (sideIm (casinC ⟨x, y⟩) y ny).re = (if nx then -atan2R |x| (asN x y) else atan2R |x| (asN x y)) ∧
    (sideIm (casinC ⟨x, y⟩) y ny).im =
      if ny then -Real.arsinh (asS x y) else Real.arsinh (asS x y) := by
  obtain ⟨p1, p2, p3, p4⟩ := casinC_parts x y
  obtain ⟨s1, s2⟩ := sideIm_eq (w := casinC ⟨x, y⟩) (fun h => (p3 h).le) (fun h => (p4 h).le) b1 b2
  rw [s1, s2, p1, p2]
  exact ⟨atan2R_sgn (asN_nonneg x y) a1 a2, rfl⟩

theorem cacos_side {x y : ℝ} {ny : Bool} (b1 : 0 < y → ny = false) (b2 : y < 0 → ny = true) :
    (sideIm (cacosC ⟨x, y⟩) y (!ny)).re = 2 * atan2R (sqRe (1 - x) y) (sqRe (1 + x) y) ∧
    (sideIm (cacosC ⟨x, y⟩) y (!ny)).im =
      if ny then Real.arsinh (asS x y) else -Real.arsinh (asS x y) := by
  obtain ⟨-, p2, p3, p4⟩ := casinC_parts x y
  obtain ⟨q1, q2⟩ := cacosC_parts x y
  obtain ⟨s1, s2⟩ := sideIm_eq' (w := cacosC ⟨x, y⟩)
    (fun h => by rw [q2]; exact neg_nonpos.2 (p3 h).le)
    (fun h => by rw [q2]; exact neg_nonneg.2 (p4 h).le) b1 b2
  rw [s1, s2, q1, q2, abs_neg, p2]
  exact ⟨rfl, rfl⟩

/-- Dividing by `π` commutes with choosing the side. -/
theorem sideIm_div (w : ℂ) (y : ℝ) (neg : Bool) :
    (sideIm (w / (Real.pi : ℂ)) y neg).re = (sideIm w y neg).re * Real.pi⁻¹ ∧
      (sideIm (w / (Real.pi : ℂ)) y neg).im = (sideIm w y neg).im * Real.pi⁻¹ := by
  have hp : 0 < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
  unfold sideIm
  by_cases h : y = 0
  · rw [ite_eq_left h, ite_eq_left h, Complex.div_ofReal_re, Complex.div_ofReal_im]
    refine ⟨div_eq_mul_inv _ _, ?_⟩
    change (if neg = true then -|w.im / Real.pi| else |w.im / Real.pi|) =
      (if neg = true then -|w.im| else |w.im|) * Real.pi⁻¹
    rw [div_eq_mul_inv, abs_mul, abs_of_pos hp]
    cases neg
    · rfl
    · exact (neg_mul _ _).symm
  · rw [ite_eq_right h, ite_eq_right h, Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact ⟨div_eq_mul_inv _ _, div_eq_mul_inv _ _⟩

/-! ## Zeros -/

theorem sqIm_zero {u : ℝ} (h : 0 ≤ u) : sqIm u 0 = 0 := by
  unfold sqIm
  rw [ite_eq_right (not_lt.2 h)]; unfold sqOth; rw [abs_zero, zero_div]

theorem sqRe_zero {u : ℝ} (h : u ≤ 0) : sqRe u 0 = 0 := by
  have hn : Hypot.norm u 0 = |u| := by unfold Hypot.norm; simp [Real.sqrt_sq_eq_abs]
  rw [sqRe_eq, hn, abs_of_nonpos h]; simp

/-- `Im arcsin x = 0` on `[-1, 1]`. -/
theorem asS_zero {x : ℝ} (h : |x| ≤ 1) : asS x 0 = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold asS
  rw [sqIm_zero (by linarith), sqIm_zero (by linarith), mul_zero, zero_mul, add_zero]

/-- `Re arccos x = 0` on `[1, ∞)`. -/
theorem acR_zero {x : ℝ} (h : 1 ≤ x) : 2 * atan2R (sqRe (1 - x) 0) (sqRe (1 + x) 0) = 0 := by
  rw [sqRe_zero (by linarith), atan2R_zero_left (sqRe_nonneg _ _), mul_zero]

end Mathri.Complex.Asin
