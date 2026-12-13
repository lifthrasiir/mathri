/-
The polynomial obligations of the binary64 kernel (`d1_core`'s `hpolyc`, `hpolys`) for its
Taylor coefficients (rounded to binary64), on `|h| ≤ 1/80`, with `εc = εs = 2^-52`: the Taylor
remainders (`cos_taylor6`, `sin_taylor7`) plus the coefficients' rounding errors.
-/
module

public import Mathri.Sin.F32.CR.Poly
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace Mathri.Sin

/-- The kernel's coefficients. -/
def d1S1 : ℚ := -6004799503160661 / 36028797018963968
def d1S2 : ℚ := 4803839602528529 / 576460752303423488
def d1S3 : ℚ := -3660068268593165 / 18446744073709551616
def d1C2 : ℚ := 6004799503160661 / 144115188075855872
def d1C3 : ℚ := -6405119470038039 / 4611686018427387904

theorem d1_polyc {h : ℝ} (hh : |h| ≤ 1 / 80) :
    |Real.cos h - 1 - h * h * (-1 / 2 + h * h * ((d1C2 : ℝ) + h * h * (d1C3 : ℝ)))| ≤
      1 / 2 ^ 52 * (h * h) := by
  have hT := cos_taylor6 h
  have e : Real.cos h - 1 - h * h * (-1 / 2 + h * h * ((d1C2 : ℝ) + h * h * (d1C3 : ℝ))) =
      (Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720)) +
        (h ^ 2) ^ 2 * (1 / 24 - d1C2) + (h ^ 2) ^ 3 * (-1 / 720 - d1C3) := by ring
  rw [e]
  have hX0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hX1 : h ^ 2 ≤ 1 / 6400 := by
    rw [← sq_abs]; nlinarith [abs_nonneg h]
  have h8 : |h| ^ 8 = (h ^ 2) ^ 4 := by rw [← sq_abs h]; ring
  rw [h8] at hT
  have c2 : |(1 / 24 - (d1C2 : ℝ))| ≤ 1 / 2 ^ 58 := by unfold d1C2; push_cast; norm_num [abs_le]
  have c3 : |(-1 / 720 - (d1C3 : ℝ))| ≤ 1 / 2 ^ 60 := by unfold d1C3; push_cast; norm_num [abs_le]
  have t2 : |(h ^ 2) ^ 2 * (1 / 24 - (d1C2 : ℝ))| ≤ h ^ 2 * (1 / 6400 * (1 / 2 ^ 58)) := by
    rw [abs_mul, abs_of_nonneg (by positivity), pow_two (h ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hX1 c2 (abs_nonneg _) (by norm_num)) hX0
  have t3 : |(h ^ 2) ^ 3 * (-1 / 720 - (d1C3 : ℝ))| ≤ h ^ 2 * (1 / 6400 ^ 2 * (1 / 2 ^ 60)) := by
    rw [abs_mul, abs_of_nonneg (by positivity), pow_succ, pow_two (h ^ 2), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hX0
    rw [← mul_assoc]
    exact mul_le_mul (by nlinarith) c3 (abs_nonneg _) (by positivity)
  have t1 : (h ^ 2) ^ 4 / 40320 ≤ h ^ 2 * (1 / 6400 ^ 3 / 40320) := by
    have : (h ^ 2) ^ 3 ≤ (1 / 6400) ^ 3 := pow_le_pow_left₀ hX0 hX1 3
    have e4 : (h ^ 2) ^ 4 = h ^ 2 * (h ^ 2) ^ 3 := by ring
    rw [e4, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hX0
    have : (1 / 6400 : ℝ) ^ 3 = 1 / 6400 ^ 3 := by norm_num
    linarith
  have := abs_add_le ((Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720)) +
    (h ^ 2) ^ 2 * (1 / 24 - (d1C2 : ℝ))) ((h ^ 2) ^ 3 * (-1 / 720 - (d1C3 : ℝ)))
  have := abs_add_le (Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720))
    ((h ^ 2) ^ 2 * (1 / 24 - (d1C2 : ℝ)))
  rw [show h * h = h ^ 2 by ring]
  have : h ^ 2 * (1 / 6400 ^ 3 / 40320) + h ^ 2 * (1 / 6400 * (1 / 2 ^ 58)) +
      h ^ 2 * (1 / 6400 ^ 2 * (1 / 2 ^ 60)) ≤ 1 / 2 ^ 52 * h ^ 2 := by
    rw [← mul_add, ← mul_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) hX0
  linarith

theorem d1_polys {h : ℝ} (hh : |h| ≤ 1 / 80) :
    |Real.sin h - h - h * (h * h) *
      ((d1S1 : ℝ) + h * h * ((d1S2 : ℝ) + h * h * (d1S3 : ℝ)))| ≤
      1 / 2 ^ 52 * (|h| * (h * h)) := by
  have hT := sin_taylor7 h
  set P := |h| * (h * h) with hP
  have hP0 : 0 ≤ P := mul_nonneg (abs_nonneg h) (mul_self_nonneg h)
  have hs : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
  have hm : h * h = |h| ^ 2 := by rw [← hs]; ring
  have hX0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hX1 : h ^ 2 ≤ 1 / 6400 := by
    rw [← sq_abs]; nlinarith [abs_nonneg h]
  have e : Real.sin h - h - h * (h * h) * ((d1S1 : ℝ) + h * h * ((d1S2 : ℝ) + h * h * (d1S3 : ℝ))) =
      (Real.sin h - (h - h ^ 3 / 6 + h ^ 5 / 120 - h ^ 7 / 5040)) +
        h ^ 3 * ((-1 / 6 - d1S1) + h ^ 2 * (1 / 120 - d1S2) + (h ^ 2) ^ 2 * (-1 / 5040 - d1S3)) := by
    ring
  rw [e]
  have hh3 : |h ^ 3| = P := by rw [hP, abs_pow, hm]; ring
  have h9 : |h| ^ 9 = P * (h ^ 2) ^ 3 := by rw [hP, hm, hs]; ring
  rw [h9] at hT
  have c1 : |(-1 / 6 - (d1S1 : ℝ))| ≤ 1 / 2 ^ 56 := by unfold d1S1; push_cast; norm_num [abs_le]
  have c2 : |(1 / 120 - (d1S2 : ℝ))| ≤ 1 / 2 ^ 60 := by unfold d1S2; push_cast; norm_num [abs_le]
  have c3 : |(-1 / 5040 - (d1S3 : ℝ))| ≤ 1 / 2 ^ 60 := by unfold d1S3; push_cast; norm_num [abs_le]
  have hq : |(-1 / 6 - (d1S1 : ℝ)) + h ^ 2 * (1 / 120 - d1S2) + (h ^ 2) ^ 2 * (-1 / 5040 - d1S3)| ≤
      1 / 2 ^ 56 + 1 / 2 ^ 60 + 1 / 2 ^ 60 := by
    have a1 := abs_add_le ((-1 / 6 - (d1S1 : ℝ)) + h ^ 2 * (1 / 120 - d1S2))
      ((h ^ 2) ^ 2 * (-1 / 5040 - d1S3))
    have a2 := abs_add_le (-1 / 6 - (d1S1 : ℝ)) (h ^ 2 * (1 / 120 - d1S2))
    have b2 : |h ^ 2 * (1 / 120 - (d1S2 : ℝ))| ≤ 1 / 2 ^ 60 := by
      rw [abs_mul, abs_of_nonneg hX0]
      nlinarith [abs_nonneg (1 / 120 - (d1S2 : ℝ))]
    have b3 : |(h ^ 2) ^ 2 * (-1 / 5040 - (d1S3 : ℝ))| ≤ 1 / 2 ^ 60 := by
      have : (h ^ 2) ^ 2 ≤ 1 := by nlinarith
      rw [abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg (-1 / 5040 - (d1S3 : ℝ))]
    linarith
  have t2 : |h ^ 3 * ((-1 / 6 - (d1S1 : ℝ)) + h ^ 2 * (1 / 120 - d1S2) +
      (h ^ 2) ^ 2 * (-1 / 5040 - d1S3))| ≤ P * (1 / 2 ^ 56 + 1 / 2 ^ 60 + 1 / 2 ^ 60) := by
    rw [abs_mul, hh3]; exact mul_le_mul_of_nonneg_left hq hP0
  have t1 : P * (h ^ 2) ^ 3 / 362880 ≤ P * (1 / 6400 ^ 3 / 362880) := by
    have : (h ^ 2) ^ 3 ≤ (1 / 6400) ^ 3 := pow_le_pow_left₀ hX0 hX1 3
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    have : (1 / 6400 : ℝ) ^ 3 = 1 / 6400 ^ 3 := by norm_num
    linarith
  have := abs_add_le (Real.sin h - (h - h ^ 3 / 6 + h ^ 5 / 120 - h ^ 7 / 5040))
    (h ^ 3 * ((-1 / 6 - (d1S1 : ℝ)) + h ^ 2 * (1 / 120 - d1S2) + (h ^ 2) ^ 2 * (-1 / 5040 - d1S3)))
  have : P * (1 / 6400 ^ 3 / 362880) + P * (1 / 2 ^ 56 + 1 / 2 ^ 60 + 1 / 2 ^ 60) ≤
      1 / 2 ^ 52 * P := by
    rw [← mul_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) hP0
  linarith

end Mathri.Sin
