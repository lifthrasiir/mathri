/-
`arcsin` near zero to the third order: for `0 < t ≤ 2^-12`,
`t + t³/6 ≤ arcsin t ≤ t + t³/6 + t⁵/10`, from the Taylor polynomial of `sin` of degree 4.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathri.Real.SinTaylor
import Mathlib.Analysis.Real.Pi.Bounds
import FloatLib.Numerics.Enclosure.Trigonometric.SinCosProof

@[expose] public section

open _root_.Real Finset

namespace Mathri.Real

/-- `|sin y - (y - y³/6)| ≤ |y|⁵/120`. -/
theorem abs_sin_sub_cube_le (y : ℝ) : |Real.sin y - (y - y ^ 3 / 6)| ≤ |y| ^ 5 / 120 := by
  have h := abs_sin_sub_taylor_le y 4
  have e : ∑ i ∈ range (4 + 1), iteratedDeriv i Real.sin 0 * y ^ i / (i.factorial : ℝ) =
      y - y ^ 3 / 6 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
    ring
  rw [e] at h
  simpa [Nat.factorial] using h

/-- `y ≤ arcsin t` from `sin y ≤ t`, and `arcsin t ≤ y` from `t ≤ sin y`, for `0 ≤ y ≤ 1`. -/
private theorem arcsin_cmp {t y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Real.sin y ≤ t → y ≤ arcsin t) ∧ (t ≤ Real.sin y → arcsin t ≤ y) := by
  have hpi := pi_gt_three
  have e := arcsin_sin (x := y) (by linarith only [hy0, hpi]) (by linarith only [hy1, hpi])
  exact ⟨fun h => e ▸ arcsin_le_arcsin h, fun h => e ▸ arcsin_le_arcsin h⟩

/-- The lower bound's polynomial: `s = t²`, `Y = 1 + s/6`. -/
private theorem lo_poly {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2 ^ 24) :
    1 + s / 6 - s * (1 + s / 6) ^ 3 / 6 + s ^ 2 * (1 + s / 6) ^ 5 / 120 ≤ 1 := by
  have c3 : 1 + s / 2 ≤ (1 + s / 6) ^ 3 := by nlinarith only [h0, sq_nonneg s, pow_nonneg h0 3]
  have c5 : (1 + s / 6) ^ 5 ≤ 2 := by
    have : 1 + s / 6 ≤ 1 + 1 / 8 := by linarith only [h1]
    calc (1 + s / 6) ^ 5 ≤ (1 + 1 / 8) ^ 5 := pow_le_pow_left₀ (by positivity) this 5
      _ ≤ 2 := by norm_num
  have a : s * (1 + s / 2) ≤ s * (1 + s / 6) ^ 3 := mul_le_mul_of_nonneg_left c3 h0
  have b : s ^ 2 * (1 + s / 6) ^ 5 ≤ s ^ 2 * 2 := mul_le_mul_of_nonneg_left c5 (sq_nonneg s)
  nlinarith only [a, b, sq_nonneg s]

/-- The upper bound's polynomial: `s = t²`, `Y = 1 + s/6 + s²/10`. -/
private theorem hi_poly {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2 ^ 24) :
    1 ≤ (1 + s / 6 + s ^ 2 / 10) - s * (1 + s / 6 + s ^ 2 / 10) ^ 3 / 6 -
      s ^ 2 * (1 + s / 6 + s ^ 2 / 10) ^ 5 / 120 := by
  set a := s / 6 + s ^ 2 / 10 with ha
  have ha0 : 0 ≤ a := by positivity
  have hs1 : s ≤ 1 / 100 := by linarith only [h1]
  have ha1 : a ≤ s / 5 := by
    have : s ^ 2 ≤ s * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hs1 h0
    rw [ha]; linarith only [this, h0]
  have c3 : (1 + a) ^ 3 ≤ 1 + 3 * a + 4 * a ^ 2 := by
    have : a ≤ 1 / 3 := by linarith only [ha1, hs1]
    nlinarith only [ha0, this, sq_nonneg a, mul_nonneg ha0 (sq_nonneg a)]
  have c5 : (1 + a) ^ 5 ≤ 101 / 100 := by
    have : 1 + a ≤ 1 + 1 / 2 ^ 20 := by linarith only [ha1, h1]
    calc (1 + a) ^ 5 ≤ (1 + 1 / 2 ^ 20) ^ 5 := pow_le_pow_left₀ (by positivity) this 5
      _ ≤ 101 / 100 := by norm_num
  have e : 1 + s / 6 + s ^ 2 / 10 = 1 + a := by rw [ha]; ring
  rw [e]
  have b3 : s * (1 + a) ^ 3 ≤ s * (1 + 3 * a + 4 * a ^ 2) := mul_le_mul_of_nonneg_left c3 h0
  have b5 : s ^ 2 * (1 + a) ^ 5 ≤ s ^ 2 * (101 / 100) :=
    mul_le_mul_of_nonneg_left c5 (sq_nonneg s)
  have a2 : a ^ 2 ≤ s ^ 2 / 25 := by nlinarith only [ha0, ha1]
  have b2 : s * a ^ 2 ≤ s * (s ^ 2 / 25) := mul_le_mul_of_nonneg_left a2 h0
  have s3 : s ^ 3 ≤ s ^ 2 / 100 := by nlinarith only [h0, hs1, sq_nonneg s]
  have e3 : s * (1 + 3 * a + 4 * a ^ 2) = s + s ^ 2 / 2 + 3 * s ^ 3 / 10 + 4 * (s * a ^ 2) := by
    rw [ha]; ring
  have e4 : s * (s ^ 2 / 25) = s ^ 3 / 25 := by ring
  have e1 : 1 + a = 1 + s / 6 + s ^ 2 / 10 := by rw [ha]; ring
  rw [e1]
  rw [e1] at b3 b5
  linarith only [b3, b5, b2, s3, e3, e4, sq_nonneg s]

/-- **`arcsin` to the third order**: `t + t³/6 ≤ arcsin t ≤ t + t³/6 + t⁵/10` for
`0 < t ≤ 2^-12`. -/
theorem arcsin_taylor3 {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 4096) :
    t + t ^ 3 / 6 ≤ arcsin t ∧ arcsin t ≤ t + t ^ 3 / 6 + t ^ 5 / 10 := by
  have hs0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hs1 : t ^ 2 ≤ 1 / 2 ^ 24 := by nlinarith only [h0, h1]
  constructor
  · set y := t + t ^ 3 / 6 with hy
    have hy0 : 0 ≤ y := by positivity
    have ey : y = t * (1 + t ^ 2 / 6) := by rw [hy]; ring
    have hy1 : y ≤ 1 := by
      have : 1 + t ^ 2 / 6 ≤ 2 := by linarith only [hs1]
      rw [ey]; nlinarith only [h0, this, h1]
    have hs := (abs_le.1 (abs_sin_sub_cube_le y)).2
    rw [abs_of_nonneg hy0] at hs
    have p := lo_poly hs0 hs1
    have key : y - y ^ 3 / 6 + y ^ 5 / 120 ≤ t := by
      have e : y - y ^ 3 / 6 + y ^ 5 / 120 =
          t * (1 + t ^ 2 / 6 - t ^ 2 * (1 + t ^ 2 / 6) ^ 3 / 6 +
            (t ^ 2) ^ 2 * (1 + t ^ 2 / 6) ^ 5 / 120) := by rw [ey]; ring
      rw [e]
      calc _ ≤ t * 1 := mul_le_mul_of_nonneg_left p h0.le
        _ = t := mul_one t
    exact (arcsin_cmp hy0 hy1).1 (by linarith only [hs, key])
  · set y := t + t ^ 3 / 6 + t ^ 5 / 10 with hy
    have hy0 : 0 ≤ y := by positivity
    have ey : y = t * (1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) := by rw [hy]; ring
    have hy1 : y ≤ 1 := by
      have : 1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10 ≤ 2 := by nlinarith only [hs1, hs0]
      rw [ey]; nlinarith only [h0, this, h1]
    have hs := (abs_le.1 (abs_sin_sub_cube_le y)).1
    rw [abs_of_nonneg hy0] at hs
    have p := hi_poly hs0 hs1
    have key : t ≤ y - y ^ 3 / 6 - y ^ 5 / 120 := by
      have e : y - y ^ 3 / 6 - y ^ 5 / 120 =
          t * ((1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) -
            t ^ 2 * (1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) ^ 3 / 6 -
            (t ^ 2) ^ 2 * (1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) ^ 5 / 120) := by rw [ey]; ring
      rw [e]
      calc t = t * 1 := (mul_one t).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left p h0.le
    exact (arcsin_cmp hy0 hy1).2 (by linarith only [hs, key])

end Mathri.Real
