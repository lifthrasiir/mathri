/-
`arctan` and `arcsin` near zero, for the tiny paths of the interval versions: for `0 < t < 2^-12`,
`t - t³/2 < arctan t < t` and `t < arcsin t < t + t³/2`.
-/
module

public import Mathri.Real.Atan
import Mathri.Real.PiBounds

@[expose] public section

open _root_.Real

namespace Mathri.Real

/-- `t - t³/2 < arctan t < t` for `0 < t < 2^-7`. -/
theorem arctan_small {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 128) :
    t - t ^ 3 / 2 < arctan t ∧ arctan t < t := by
  refine ⟨?_, arctan_lt_self h0⟩
  have ht1 : |t| < 1 := by rw [abs_of_pos h0]; linarith only [h1]
  have e := atan_series_err ht1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e
  norm_num at e
  rw [abs_of_pos h0] at e
  have hs : t ^ 2 < 1 / 2 := by nlinarith only [h0, h1]
  have hd : 0 < 1 - t ^ 2 := by linarith only [hs]
  -- the remainder `t⁵/(1 - t²)` is below `t³/6`
  have hr : t * (t ^ 2) ^ 2 / (1 - t ^ 2) < t ^ 3 / 6 := by
    rw [div_lt_iff₀ hd]
    have h3 : 0 < t ^ 3 := by positivity
    have : t ^ 2 < 1 / 7 := by nlinarith only [h0, h1]
    nlinarith only [h3, this]
  have := (abs_le.1 e).1
  linarith only [this, hr]

theorem arctan_tiny {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) :
    t - t ^ 3 / 2 < arctan t ∧ arctan t < t := arctan_small h0 (h1.trans (by norm_num))

/-- `t < arcsin t < t + t³/2` for `0 < t < 2^-12`. -/
theorem arcsin_tiny {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) :
    t < arcsin t ∧ arcsin t < t + t ^ 3 / 2 := by
  have hpi := _root_.Real.pi_gt_three
  constructor
  · have hs := sin_lt h0
    have := arcsin_lt_arcsin (by linarith only [neg_one_le_sin t]) hs (by linarith only [h1])
    rwa [arcsin_sin (by linarith only [h0, hpi]) (by linarith only [h1, hpi])] at this
  · set y := t + t ^ 3 / 3 with hy
    have hy0 : 0 < y := by positivity
    have h3 : 0 < t ^ 3 := by positivity
    have hy1 : y < 1 / 2048 := by
      have ht2 : t ^ 2 < 1 := by nlinarith only [h0, h1]
      have : t * t ^ 2 < t * 1 := mul_lt_mul_of_pos_left ht2 h0
      have e : t ^ 3 = t * t ^ 2 := by ring
      linarith only [h1, this, e, hy]
    -- `sin y > y - y³/6 ≥ t`
    have hs := sin_gt_sub_cube hy0
    have hyt : y ^ 3 ≤ 2 * t ^ 3 := by
      have ht2 : t ^ 2 < 1 / 2 ^ 24 := by nlinarith only [h0, h1]
      have e : y ^ 3 = t ^ 3 * (1 + t ^ 2 / 3) ^ 3 := by rw [hy]; ring
      have hc : (1 + t ^ 2 / 3) ^ 3 ≤ 2 := by
        have : 1 + t ^ 2 / 3 ≤ 1 + 1 / 4 := by linarith only [ht2]
        calc (1 + t ^ 2 / 3) ^ 3 ≤ (1 + 1 / 4) ^ 3 :=
              pow_le_pow_left₀ (by positivity) this 3
          _ ≤ 2 := by norm_num
      rw [e]; nlinarith only [h3, hc]
    have hts : t < sin y := by linarith only [hs, hyt, hy]
    have := arcsin_lt_arcsin (by linarith only [h0]) hts (sin_le_one y)
    rw [arcsin_sin (by linarith only [hy0, hpi]) (by linarith only [hy1, hpi])] at this
    linarith only [this, hy, h3]

/-- `|arctan t - t| ≤ |t|³/2` for `|t| < 2^-7`. -/
theorem arctan_sub_le {t : ℝ} (h : |t| < 1 / 128) : |arctan t - t| ≤ |t| ^ 3 / 2 := by
  have key : ∀ t : ℝ, 0 < t → t < 1 / 128 → |arctan t - t| ≤ t ^ 3 / 2 := fun t h0 h1 => by
    obtain ⟨a, b⟩ := arctan_small h0 h1
    rw [abs_le]; constructor <;> linarith only [a, b, pow_pos h0 3]
  rcases lt_trichotomy t 0 with h0 | h0 | h0
  · rw [abs_of_neg h0] at h ⊢
    have := key (-t) (by linarith only [h0]) h
    rwa [arctan_neg, show -arctan t - -t = -(arctan t - t) by ring, abs_neg] at this
  · simp [h0]
  · rw [abs_of_pos h0] at h ⊢; exact key t h0 h

/-- `|arcsin t - t| ≤ |t|³/2` for `|t| < 2^-12`. -/
theorem arcsin_sub_le {t : ℝ} (h : |t| < 1 / 4096) : |arcsin t - t| ≤ |t| ^ 3 / 2 := by
  have key : ∀ t : ℝ, 0 < t → t < 1 / 4096 → |arcsin t - t| ≤ t ^ 3 / 2 := fun t h0 h1 => by
    obtain ⟨a, b⟩ := arcsin_tiny h0 h1
    rw [abs_le]; constructor <;> linarith only [a, b, pow_pos h0 3]
  rcases lt_trichotomy t 0 with h0 | h0 | h0
  · rw [abs_of_neg h0] at h ⊢
    have := key (-t) (by linarith only [h0]) h
    rwa [arcsin_neg, show -arcsin t - -t = -(arcsin t - t) by ring, abs_neg] at this
  · simp [h0]
  · rw [abs_of_pos h0] at h ⊢; exact key t h0 h

end Mathri.Real
