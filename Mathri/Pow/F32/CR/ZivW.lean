/-
**Ziv's test of width `δ`** for a binary32 result from a binary64 approximation: with `E` within
`δ/2·R` of `R ∈ [2^-160, 2^129]` and `2^-50 ≤ δ ≤ 2^-30`, the binary64 products `E·(1 - δ)` and
`E·(1 + δ)` lie below and above `R`, so their binary32 roundings enclose `RN(R)`: when their words
agree, the upper one is `RN(R)` (`pw_zivW`), a word below `2^31`. `powf_cr` takes `δ = 2^-40`
(`Mathri.Pow.pw_ziv`).
-/
module

public import Mathri.Pow.F32.P0.Spec
import Mathri.Atan2.F32.CR.Ziv

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `e·c` for `0 < c ≤ 2`: finite, and within `u` (relative) and `η` of `val e · c`. -/
private theorem pmulW {e c : Binary64} (he : Fin64 e) (hc : Fin64 c) {cv : ℝ} (hcv : val c = cv)
    (hc0 : 0 < cv) (hc2 : cv ≤ 2) (he0 : 0 ≤ val e) (he1 : val e ≤ 2 ^ 130) :
    Fin64 (e * c) ∧ val e * cv - (u * (val e * cv) + η) ≤ val (e * c) ∧
      val (e * c) ≤ val e * cv + (u * (val e * cv) + η) := by
  have hp0 : 0 ≤ val e * cv := mul_nonneg he0 hc0.le
  have hf : Fin64 (e * c) := mul_fin he hc (by
    rw [hcv, abs_of_nonneg hp0]
    have : val e * cv ≤ 2 ^ 130 * 2 := mul_le_mul he1 hc2 hc0.le (by norm_num)
    linarith only [this, show (2 : ℝ) ^ 130 * 2 ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hr := roundAt_err (val e * cv)
  rw [← hcv, ← mul_val hf, hcv, abs_of_nonneg hp0] at hr
  rw [abs_le] at hr
  exact ⟨hf, by linarith only [hr.1], by linarith only [hr.2]⟩

/-- The infinity is not finite. -/
private theorem inf32_not_finW :
    ¬ F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) := by
  unfold F32.Fin32; decide +kernel

/-- **Ziv's test of width `δ` passes**: the upper rounding is `RN(R)`, a word below `2^31`. -/
theorem pw_zivW {e cl ch : Binary64} (hef : Fin64 e) {δ : ℝ} (hδ1 : 1 / 2 ^ 50 ≤ δ)
    (hδ2 : δ ≤ 1 / 2 ^ 30) (hcl : Fin64 cl) (hclv : val cl = 1 - δ) (hch : Fin64 ch)
    (hchv : val ch = 1 + δ) {R : ℝ} (hR0 : 1 / 2 ^ 160 ≤ R) (hR1 : R ≤ 2 ^ 129)
    (he : |val e - R| ≤ δ / 2 * R)
    (h : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (e * ch))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (e * cl)))) :
    ExecFloat.Binary.toNatBits (rndF (e * ch)) < 2 ^ 31 ∧ RN32 (rndF (e * ch)) R := by
  have he' := abs_le.1 he
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) hR0
  have hδR : δ / 2 * R ≤ R / 2 ^ 31 := by
    have : δ / 2 * R ≤ 1 / 2 ^ 30 / 2 * R :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ2]) hRp.le
    linarith only [this]
  have he0 : 0 ≤ val e := by linarith only [he'.1, hR0, hδR]
  have he1 : val e ≤ 2 ^ 130 := by linarith only [he'.2, hR1, hδR]
  obtain ⟨mL, lL, uL⟩ := pmulW hef hcl hclv (by linarith only [hδ2]) (by linarith only [hδ1])
    he0 he1
  obtain ⟨mH, lH, uH⟩ := pmulW hef hch hchv (by linarith only [hδ1]) (by linarith only [hδ2])
    he0 he1
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : 0 ≤ η := by positivity
  rw [hu] at lL uL lH uH
  -- `R·δ` against `R·2^-50`, and the product terms
  have hRδ : R * (1 / 2 ^ 50) ≤ R * δ := mul_le_mul_of_nonneg_left hδ1 hRp.le
  have hRδδ : 0 ≤ R * δ * δ := by positivity
  -- below and above `R`
  have hlo : val (e * cl) ≤ R := by
    have h1 : val e * (1 - δ) ≤ R * (1 + δ / 2) * (1 - δ) :=
      mul_le_mul_of_nonneg_right (by linarith only [he'.2]) (by linarith only [hδ2])
    have h2 : val e * (1 - δ) ≤ R := by nlinarith only [h1, hRδδ, hRδ]
    have h3 : 0 ≤ val e * (1 - δ) := mul_nonneg he0 (by linarith only [hδ2])
    have h4 : 1 / 2 ^ 53 * (val e * (1 - δ)) ≤ 1 / 2 ^ 53 * (R * (1 - δ / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith only [h1, hRδδ]
    nlinarith only [uL, h2, h4, hη, hR0, hRδ]
  have hhi : R ≤ val (e * ch) := by
    have h1 : R * (1 - δ / 2) * (1 + δ) ≤ val e * (1 + δ) :=
      mul_le_mul_of_nonneg_right (by linarith only [he'.1]) (by linarith only [hδ1])
    have h3 : 0 ≤ val e * (1 + δ) := mul_nonneg he0 (by linarith only [hδ1])
    have h4 : 1 / 2 ^ 53 * (val e * (1 + δ)) ≤ 1 / 2 ^ 53 * (R * 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have : val e ≤ R * (1 + 1 / 2 ^ 31) := by linarith only [he'.2, hδR]
      nlinarith only [this, he0, hδ2, hRp]
    have hδRδ : R * δ * δ ≤ R * δ * (1 / 2 ^ 30) :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    nlinarith only [lH, h1, h4, hη, hR0, hRδ, hδRδ]
  have hlo0 : 0 ≤ val (e * cl) := by
    have h3 : 0 ≤ val e * (1 - δ) := mul_nonneg he0 (by linarith only [hδ2])
    have h5 : val e * (1 - δ) ≥ R * (1 - 1 / 2 ^ 31) * (1 - 1 / 2 ^ 30) := by
      have : R * (1 - 1 / 2 ^ 31) ≤ val e := by linarith only [he'.1, hδR]
      exact mul_le_mul this (by linarith only [hδ2]) (by norm_num) he0
    linarith only [lL, h5, hη, hR0, h3]
  have hhi0 : 0 < val (e * ch) := by linarith only [hhi, hR0]
  have hw := Mathri.Atan2.val_of_word_eq h
  refine ⟨rnd_bits_pos mH hhi0, fun hR => ?_, fun hR => ?_⟩
  · rw [abs_of_pos hRp] at hR
    obtain ⟨zL, zLv⟩ := rnd_spec_ovf mL hlo0 (by rw [← ovf32_eq]; linarith only [hlo, hR])
    by_cases hH : val (e * ch) < 340282356779733661637539395458142568448
    · obtain ⟨zH, zHv⟩ := rnd_spec_ovf mH hhi0.le hH
      refine ⟨zH, le_antisymm ?_ (zHv ▸ Model.roundAt_mono _ hhi)⟩
      rw [hw, zLv]; exact Model.roundAt_mono _ hlo
    · exfalso
      have hi := rnd_inf mH (not_lt.1 hH)
      rw [← hw, hi] at zL
      exact inf32_not_finW zL
  · rw [abs_of_pos hRp, ovf32_eq] at hR
    rw [rnd_inf mH (by linarith only [hR, hhi])]
    unfold infOf32; rw [ite_eq_right (not_lt.2 hRp.le)]

end Mathri.Pow
