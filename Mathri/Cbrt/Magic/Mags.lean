/-
The magnitudes of the intermediate values of the magic-constant cube roots, from
`a ∈ [2^-1022, 2^1024)` and `a·r³ ∈ [0.6663, 0.7903]`: `a·r`, `r·r` and `a·r²` are normal and
far from overflow, so the products round with a relative error.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Cbrt.Magic

set_option exponentiation.threshold 4000

private theorem lo_of_cube {t c : ℝ} (ht : 0 ≤ t) (h : c ^ 3 ≤ t ^ 3) : c ≤ t := by
  by_contra h'
  push Not at h'
  exact absurd h (not_le.2 (pow_lt_pow_left₀ h' ht (by norm_num)))

private theorem hi_of_cube {t c : ℝ} (hc : 0 ≤ c) (h : t ^ 3 ≤ c ^ 3) : t ≤ c := by
  by_contra h'
  push Not at h'
  exact absurd h (not_le.2 (pow_lt_pow_left₀ h' hc (by norm_num)))

/-- The magnitudes. -/
theorem mags {a r : ℝ} (ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ a) (ha2 : a < 2 ^ (1024 : ℤ)) (hr : 0 < r)
    (hU1 : 6663 / 10000 ≤ a * r ^ 3) (hU2 : a * r ^ 3 ≤ 7903 / 10000) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ a * r ∧ a * r ≤ 2 ^ (1023 : ℤ) ∧
    (2 : ℝ) ^ (-1022 : ℤ) ≤ r * r ∧ r * r ≤ 2 ^ (1023 : ℤ) ∧
    (2 : ℝ) ^ (-1000 : ℤ) ≤ a * r ^ 2 ∧ a * r ^ 2 ≤ 2 ^ (342 : ℤ) := by
  have hp : (0 : ℝ) < 2 ^ (-1022 : ℤ) := by positivity
  have hp2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by norm_num
  have ha : 0 < a := lt_of_lt_of_le hp ha1
  have e1 : (a * r) ^ 3 = a ^ 2 * (a * r ^ 3) := by ring
  have e2 : (a * r ^ 2) ^ 3 = a * (a * r ^ 3) ^ 2 := by ring
  have hq : (0 : ℝ) < 2 ^ (1023 : ℤ) := by positivity
  have ha3 : a ^ 2 ≤ 2 ^ (2048 : ℤ) := by
    have : a ^ 2 ≤ ((2 : ℝ) ^ (1024 : ℤ)) ^ 2 := pow_le_pow_left₀ ha.le ha2.le 2
    refine this.trans (le_of_eq ?_); norm_num
  have ha4 : ((2 : ℝ) ^ (-1022 : ℤ)) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hp.le ha1 2
  have hU0 : 0 < a * r ^ 3 := by linarith only [hU1]
  have t1 : 0 ≤ a * r := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply lo_of_cube t1
    rw [e1]
    have : ((2 : ℝ) ^ (-1022 : ℤ)) ^ 3 = ((2 : ℝ) ^ (-1022 : ℤ)) ^ 2 * 2 ^ (-1022 : ℤ) := by ring
    rw [this]
    calc ((2 : ℝ) ^ (-1022 : ℤ)) ^ 2 * 2 ^ (-1022 : ℤ)
        ≤ ((2 : ℝ) ^ (-1022 : ℤ)) ^ 2 * (6663 / 10000) :=
          mul_le_mul_of_nonneg_left (by linarith only [hp2]) (sq_nonneg _)
      _ ≤ a ^ 2 * (6663 / 10000) := mul_le_mul_of_nonneg_right ha4 (by norm_num)
      _ ≤ a ^ 2 * (a * r ^ 3) := mul_le_mul_of_nonneg_left hU1 (sq_nonneg a)
  · apply hi_of_cube hq.le
    rw [e1]
    have : (2 : ℝ) ^ (2048 : ℤ) ≤ ((2 : ℝ) ^ (1023 : ℤ)) ^ 3 := by norm_num
    calc a ^ 2 * (a * r ^ 3) ≤ a ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith only [hU2]) (sq_nonneg a)
      _ ≤ _ := by linarith only [ha3, this]
  · have rlo : (2 : ℝ) ^ (-342 : ℤ) ≤ r := by
      apply lo_of_cube hr.le
      have h5 : ((2 : ℝ) ^ (-342 : ℤ)) ^ 3 * 2 ^ (1024 : ℤ) = 1 / 4 := by norm_num
      have h4 : a * r ^ 3 ≤ 2 ^ (1024 : ℤ) * r ^ 3 :=
        mul_le_mul_of_nonneg_right ha2.le (pow_pos hr 3).le
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (1024 : ℤ))
      have hc4 := mul_comm (r ^ 3) ((2 : ℝ) ^ (1024 : ℤ))
      have h4' : a * r ^ 3 ≤ r ^ 3 * 2 ^ (1024 : ℤ) := by linarith only [h4, hc4]
      rw [h5]; linarith only [h4', hU1]
    have : ((2 : ℝ) ^ (-342 : ℤ)) * 2 ^ (-342 : ℤ) ≤ r * r :=
      mul_le_mul rlo rlo (by positivity) hr.le
    exact le_trans (by norm_num) this
  · have rhi : r ≤ 2 ^ (341 : ℤ) := by
      apply hi_of_cube (by positivity)
      have h5 : ((2 : ℝ) ^ (341 : ℤ)) ^ 3 = 2 ^ (1023 : ℤ) := by norm_num
      have h4 : 2 ^ (-1022 : ℤ) * r ^ 3 ≤ a * r ^ 3 :=
        mul_le_mul_of_nonneg_right ha1 (pow_pos hr 3).le
      have h6 : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ (1023 : ℤ) = 2 := by norm_num
      refine le_of_mul_le_mul_left ?_ hp
      rw [h5]; linarith only [h4, hU2, h6]
    have hr0 : (0 : ℝ) ≤ r := hr.le
    have : r * r ≤ 2 ^ (341 : ℤ) * 2 ^ (341 : ℤ) := mul_le_mul rhi rhi hr0 (by positivity)
    exact le_trans this (by norm_num)
  · apply lo_of_cube (by positivity)
    rw [e2]
    have hU2' : (4 / 10 : ℝ) ≤ (a * r ^ 3) ^ 2 := by nlinarith only [hU1]
    have : ((2 : ℝ) ^ (-1000 : ℤ)) ^ 3 ≤ 2 ^ (-1022 : ℤ) * (4 / 10) := by norm_num
    calc ((2 : ℝ) ^ (-1000 : ℤ)) ^ 3 ≤ 2 ^ (-1022 : ℤ) * (4 / 10) := this
      _ ≤ a * (4 / 10) := mul_le_mul_of_nonneg_right ha1 (by norm_num)
      _ ≤ a * (a * r ^ 3) ^ 2 := mul_le_mul_of_nonneg_left hU2' ha.le
  · apply hi_of_cube (by positivity)
    rw [e2]
    have hU3 : (a * r ^ 3) ^ 2 ≤ 1 := by nlinarith only [hU2, hU0]
    have : (2 : ℝ) ^ (1024 : ℤ) ≤ ((2 : ℝ) ^ (342 : ℤ)) ^ 3 := by norm_num
    calc a * (a * r ^ 3) ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left hU3 ha.le
      _ ≤ _ := by linarith only [ha2, this]

end Mathri.Cbrt.Magic
