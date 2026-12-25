/-
One step of Stirling's formula: with `d z = (z + 1/2)·log(1 + 1/z) - 1 + stirP (z + 1) - stirP z`,
the logarithm of the ratio of `Γ` and its approximation changes by `-d z` from `z` to `z + 1`. The
Bernoulli series cancels the Taylor series of the logarithm up to `z^-13`, and `‖d z‖ ≤ ‖z‖^-14 / 2`
for `Re z > 0`, `‖z‖ ≥ 12` (`step_le`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

namespace Mathri.Complex.Tgamma

/-- Six terms of the Bernoulli series of `log Γ`. -/
noncomputable def stirP (z : ℂ) : ℂ :=
  1 / (12 * z) - 1 / (360 * z ^ 3) + 1 / (1260 * z ^ 5) - 1 / (1680 * z ^ 7) + 1 / (1188 * z ^ 9) -
    691 / (360360 * z ^ 11)

/-- The change of the approximation of `log Γ` from `z` to `z + 1`, less `log z`. -/
noncomputable def stirD (z : ℂ) : ℂ :=
  (z + 1 / 2) * Complex.log (1 + 1 / z) - 1 + stirP (z + 1) - stirP z

/-- `log(1 + w)` to `w^14`. -/
private noncomputable def logT (w : ℂ) : ℂ :=
  w - 1 / 2 * w ^ 2 + 1 / 3 * w ^ 3 - 1 / 4 * w ^ 4 + 1 / 5 * w ^ 5 - 1 / 6 * w ^ 6 + 1 / 7 * w ^ 7 -
    1 / 8 * w ^ 8 + 1 / 9 * w ^ 9 - 1 / 10 * w ^ 10 + 1 / 11 * w ^ 11 - 1 / 12 * w ^ 12 +
    1 / 13 * w ^ 13 - 1 / 14 * w ^ 14

/-- What the cancellation leaves. -/
private noncomputable def rest (w : ℂ) : ℂ :=
  (1 / 60 + w * (-89 / 240 + w * (-41 / 15 + w * (-3211 / 360 + w * (-67489 / 3780 + w * (-366347 / 15120 + w * (-240488 / 10395 + w * (-108391 / 6930 + w * (-101929 / 13860 + w * (-55 / 24 + w * (-155 / 364 + w * (-1 / 28))))))))))))

private theorem logT_eq (w : ℂ) : Complex.logTaylor 15 w = logT w := by
  unfold Complex.logTaylor logT
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- The cancellation. -/
private theorem cancel {w : ℂ} (h0 : w ≠ 0) (h1 : 1 + w ≠ 0) :
    (1 / w + 1 / 2) * logT w - 1 + stirP (1 / w + 1) - stirP (1 / w) =
      w ^ 14 * rest w / (1 + w) ^ 11 := by
  have e : 1 / w + 1 = (1 + w) / w := by field_simp
  rw [e]
  unfold logT stirP rest
  field_simp
  ring

private theorem horner {w b : ℂ} {a : ℂ} {A B C : ℝ} (hw : ‖w‖ ≤ 1 / 12) (hb : ‖b‖ ≤ B) (ha : ‖a‖ ≤ A)
    (hC : A + 1 / 12 * B ≤ C) : ‖a + w * b‖ ≤ C := by
  have h1 := norm_add_le a (w * b)
  have h2 : ‖w * b‖ ≤ 1 / 12 * B := by
    rw [norm_mul]; exact mul_le_mul hw hb (norm_nonneg _) (by norm_num)
  linarith only [h1, h2, ha, hC]

private theorem rest_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 12) : ‖rest w‖ ≤ 1 / 5 := by
  unfold rest
  refine horner hw (horner hw (horner hw (horner hw (horner hw (horner hw (horner hw (horner hw (horner hw (horner hw (horner hw (by simp; norm_num : ‖(-1 / 28 : ℂ)‖ ≤ 1)
    (by simp; norm_num : _ ≤ (9/20 : ℝ)) (by norm_num : _ ≤ (11/20 : ℝ)))
    (by simp; norm_num : _ ≤ (23/10 : ℝ)) (by norm_num : _ ≤ (47/20 : ℝ)))
    (by simp; norm_num : _ ≤ (37/5 : ℝ)) (by norm_num : _ ≤ (38/5 : ℝ)))
    (by simp; norm_num : _ ≤ (313/20 : ℝ)) (by norm_num : _ ≤ (163/10 : ℝ)))
    (by simp; norm_num : _ ≤ (463/20 : ℝ)) (by norm_num : _ ≤ (491/20 : ℝ)))
    (by simp; norm_num : _ ≤ (97/4 : ℝ)) (by norm_num : _ ≤ (263/10 : ℝ)))
    (by simp; norm_num : _ ≤ (179/10 : ℝ)) (by norm_num : _ ≤ (201/10 : ℝ)))
    (by simp; norm_num : _ ≤ (179/20 : ℝ)) (by norm_num : _ ≤ (213/20 : ℝ)))
    (by simp; norm_num : _ ≤ (11/4 : ℝ)) (by norm_num : _ ≤ (73/20 : ℝ)))
    (by simp; norm_num : _ ≤ (2/5 : ℝ)) (by norm_num : _ ≤ (3/4 : ℝ)))
    (by simp; norm_num : _ ≤ (1/20 : ℝ)) (by norm_num)

/-- **One step.** -/
theorem step_le {z : ℂ} (hre : 0 < z.re) (h : 12 ≤ ‖z‖) : ‖stirD z‖ ≤ 1 / 2 * (‖z‖ ^ 14)⁻¹ := by
  have hz : z ≠ 0 := by rintro rfl; simp at hre
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, z = 1 / w := ⟨1 / z, by simp⟩
  have hw0 : w ≠ 0 := by rintro rfl; simp at hz
  rw [norm_div, norm_one] at h ⊢
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hw : ‖w‖ ≤ 1 / 12 := by rw [le_div_iff₀ hn] at h; linarith only [h]
  have hwr : 0 < w.re := by
    rw [one_div, Complex.inv_re] at hre
    exact (div_pos_iff_of_pos_right (Complex.normSq_pos.2 hw0)).1 hre
  have h1w : 1 ≤ ‖1 + w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re]; linarith only [hwr]
  have h1 : 1 + w ≠ 0 := norm_pos_iff.1 (by linarith only [h1w])
  have hT := Complex.norm_log_sub_logTaylor_le 14 (hw.trans_lt (by norm_num))
  rw [logT_eq] at hT
  have e : stirD (1 / w) = (1 + w / 2) / w * (Complex.log (1 + w) - logT w) +
      w ^ 14 * rest w / (1 + w) ^ 11 := by
    rw [← cancel hw0 h1]
    unfold stirD
    rw [one_div_one_div]
    field_simp
    ring
  have b1 : ‖w ^ 14 * rest w / (1 + w) ^ 11‖ ≤ ‖w‖ ^ 14 * (1 / 5) := by
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    refine (div_le_self (by positivity) (one_le_pow₀ h1w)).trans ?_
    exact mul_le_mul_of_nonneg_left (rest_le hw) (by positivity)
  have b2 : ‖(1 + w / 2) / w * (Complex.log (1 + w) - logT w)‖ ≤ ‖w‖ ^ 14 * (1 / 10) := by
    rw [norm_mul, norm_div, div_mul_eq_mul_div, div_le_iff₀ hn]
    have b3 : ‖1 + w / 2‖ ≤ 25 / 24 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_div, Complex.norm_ofNat]; linarith only [hw]
    have b4 : ‖w‖ ^ (14 + 1) * (1 - ‖w‖)⁻¹ / ((14 : ℕ) + 1) ≤ ‖w‖ ^ 15 * (12 / 11) / 15 := by
      have : (1 - ‖w‖)⁻¹ ≤ 12 / 11 := by
        rw [inv_le_comm₀ (by linarith only [hw]) (by norm_num)]; linarith only [hw]
      norm_num only
      gcongr
    have b5 := mul_le_mul b3 (hT.trans b4) (norm_nonneg _) (by norm_num)
    have b6 : 0 ≤ ‖w‖ ^ 15 := by positivity
    rw [show ‖w‖ ^ 14 * (1 / 10) * ‖w‖ = 1 / 10 * ‖w‖ ^ 15 by ring]
    linarith only [b5, b6]
  have b7 : ((1 / ‖w‖) ^ 14)⁻¹ = ‖w‖ ^ 14 := by rw [one_div, inv_pow, inv_inv]
  rw [e, b7]
  have b8 : 0 ≤ ‖w‖ ^ 14 := by positivity
  linarith only [norm_add_le ((1 + w / 2) / w * (Complex.log (1 + w) - logT w))
    (w ^ 14 * rest w / (1 + w) ^ 11), b1, b2, b8]

end Mathri.Complex.Tgamma
