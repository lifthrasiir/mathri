/-
**Ziv's test of `powf_cr`**: with `E` within `2^-41·R` of `R = |x|^y ∈ [2^-160, 2^129]`, the
binary64 products `E·(1 - 2^-40)` and `E·(1 + 2^-40)` lie below and above `R`, so their binary32
roundings `lo`, `hi` enclose `RN(R)`: when their words agree, `hi` is `RN(R)` (`pw_ziv`), a word
below `2^31`.
-/
module

public import Mathri.Pow.F32.P0.Spec
public import Mathri.Atan2.F32.CR.Ziv

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1 - 2^-40` and `1 + 2^-40` in binary64. -/
def wPlo : Nat := 0x3fefffffffffe000
def wPhi : Nat := 0x3ff0000000001000

private theorem wPlo_spec : Fin64 (f64w wPlo) ∧ val (f64w wPlo) = 1 - 1 / 2 ^ 40 := by
  obtain ⟨f, v⟩ := of_decodes (w := wPlo) (q := 1099511627775 / 1099511627776) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem wPhi_spec : Fin64 (f64w wPhi) ∧ val (f64w wPhi) = 1 + 1 / 2 ^ 40 := by
  obtain ⟨f, v⟩ := of_decodes (w := wPhi) (q := 1099511627777 / 1099511627776) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `e·c` for `c = 1 ± 2^-40`: finite, and within `u` (relative) and `η` of `val e · c`. -/
private theorem pmul {e c : Binary64} (he : Fin64 e) (hc : Fin64 c) {cv : ℝ} (hcv : val c = cv)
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
private theorem inf32_not_fin : ¬ F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) := by
  unfold F32.Fin32; decide +kernel

/-- **Ziv's test passes**: `hi` is `RN(R)`, a word below `2^31`. -/
theorem pw_ziv {e : Binary64} (hef : Fin64 e) {R : ℝ} (hR0 : 1 / 2 ^ 160 ≤ R) (hR1 : R ≤ 2 ^ 129)
    (he : |val e - R| ≤ 1 / 2 ^ 41 * R)
    (h : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (e * f64w wPhi))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (e * f64w wPlo)))) :
    ExecFloat.Binary.toNatBits (rndF (e * f64w wPhi)) < 2 ^ 31 ∧
      RN32 (rndF (e * f64w wPhi)) R := by
  obtain ⟨fL, vL⟩ := wPlo_spec
  obtain ⟨fH, vH⟩ := wPhi_spec
  have he' := abs_le.1 he
  have he0 : 0 ≤ val e := by linarith only [he'.1, hR0]
  have he1 : val e ≤ 2 ^ 130 := by linarith only [he'.2, hR1]
  obtain ⟨mL, lL, uL⟩ := pmul hef fL vL (by norm_num) (by norm_num) he0 he1
  obtain ⟨mH, lH, uH⟩ := pmul hef fH vH (by norm_num) (by norm_num) he0 he1
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at lL uL lH uH
  -- below and above `R`
  have hlo : val (e * f64w wPlo) ≤ R := by
    have h1 : val e * (1 - 1 / 2 ^ 40) ≤ R * (1 + 1 / 2 ^ 41) * (1 - 1 / 2 ^ 40) :=
      mul_le_mul_of_nonneg_right (by linarith only [he'.2]) (by norm_num)
    nlinarith only [uL, h1, hη, hR0]
  have hhi : R ≤ val (e * f64w wPhi) := by
    have h1 : R * (1 - 1 / 2 ^ 41) * (1 + 1 / 2 ^ 40) ≤ val e * (1 + 1 / 2 ^ 40) :=
      mul_le_mul_of_nonneg_right (by linarith only [he'.1]) (by norm_num)
    nlinarith only [lH, h1, hη, hR0]
  have hlo0 : 0 ≤ val (e * f64w wPlo) := by nlinarith only [lL, he'.1, hR0, hη]
  have hhi0 : 0 < val (e * f64w wPhi) := by linarith only [hhi, hR0]
  have hw := Mathri.Atan2.val_of_word_eq h
  refine ⟨rnd_bits_pos mH hhi0, fun hR => ?_, fun hR => ?_⟩
  · rw [abs_of_pos (by linarith only [hR0])] at hR
    obtain ⟨zL, zLv⟩ := rnd_spec_ovf mL hlo0 (by rw [← ovf32_eq]; linarith only [hlo, hR])
    by_cases hH : val (e * f64w wPhi) < 340282356779733661637539395458142568448
    · obtain ⟨zH, zHv⟩ := rnd_spec_ovf mH hhi0.le hH
      refine ⟨zH, le_antisymm ?_ (zHv ▸ Model.roundAt_mono _ hhi)⟩
      rw [hw, zLv]; exact Model.roundAt_mono _ hlo
    · exfalso
      have hi := rnd_inf mH (not_lt.1 hH)
      rw [← hw, hi] at zL
      exact inf32_not_fin zL
  · rw [abs_of_pos (by linarith only [hR0]), ovf32_eq] at hR
    rw [rnd_inf mH (by linarith only [hR, hhi])]
    unfold infOf32; rw [ite_eq_right (not_lt.2 (by linarith only [hR0]))]

end Mathri.Pow
