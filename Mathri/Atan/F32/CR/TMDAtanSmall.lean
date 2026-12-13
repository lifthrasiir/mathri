/-
The binary32 `atan` outside the regions of `Mathri.Atan.F32.CR.AtanCert`:

* `0 ≤ x < 2^-12`: `arctan x ± 12·2^-53·arctan x` round to `x`, since
  `x - 0.4·x³ ≤ arctan x ≤ x` (`atan_small`);
* `x ≥ 2^26`: they round to `13176795·2^-23`, since `π/2 - 2^-26 ≤ arctan x < π/2`
  (`good_large`).
-/
module

public import Mathri.Atan.F32.CR.TMDSmall
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.ArcTMD` for `arctan` at an input `v` outside the hard cases. -/
def GoodAt (v : ℝ) : Prop :=
  Model.roundAt fmt (arctan v - atanfB (arctan v)) = Model.roundAt fmt (arctan v + atanfB (arctan v))

/-- `v - 0.4·v³ ≤ arctan v ≤ v` for `0 ≤ v ≤ 2^-12`. -/
private theorem atan_small {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2 ^ 12) :
    v - v ^ 3 * (4 / 10) ≤ arctan v ∧ arctan v ≤ v := by
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 24 := by
    calc v ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := by gcongr
      _ = _ := by norm_num
  have e := Mathri.Real.atan_series_err (h := v) (by rw [abs_of_nonneg h0]; linarith only [h1]) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e
  rw [abs_of_nonneg h0] at e
  have hd : 0 < 1 - v ^ 2 := by linarith only [hv2]
  have hv3 : 0 ≤ v ^ 3 := by positivity
  have hr : v * (v ^ 2) ^ 2 / (1 - v ^ 2) ≤ v ^ 3 / 15 := by
    rw [div_le_div_iff₀ hd (by norm_num)]
    have : v ^ 3 * v ^ 2 ≤ v ^ 3 * (1 / 2 ^ 24) := mul_le_mul_of_nonneg_left hv2 hv3
    have e2 : v * (v ^ 2) ^ 2 * 15 = 15 * (v ^ 3 * v ^ 2) := by ring
    have e3 : v ^ 3 * (1 - v ^ 2) = v ^ 3 - v ^ 3 * v ^ 2 := by ring
    rw [e2, e3]; linarith only [this, hv3]
  have e1 := (abs_le.1 e).1
  norm_num at e1
  exact ⟨by linarith only [e1, hr, hv3], arctan_le_self h0⟩

/-- A normal binary32 `v = M·s ≤ 2^-12`, `2^23 ≤ M < 2^24`: `arctan v ± b` round to `v`. -/
private theorem atan_small_normal {M : ℕ} (hM1 : 2 ^ 23 ≤ M) (hM2 : M < 2 ^ 24) {KB : ℤ} (hKB : -126 ≤ KB)
    (hv : (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 12) : GoodAt (M * 2 ^ ulpE KB) := by
  set s : ℝ := 2 ^ ulpE KB with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hKs : (2 : ℝ) ^ KB = 2 ^ 23 * s := by
    rw [hs, show ulpE KB = KB - 23 by unfold ulpE; omega, zpow_sub₀ (by norm_num)]
    field_simp
  have hK1 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * s := by
    rw [zpow_add_one₀ (by norm_num), hKs]; ring
  have hMr1 : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM1
  have hMr2 : (M : ℝ) + 1 ≤ 2 ^ 24 := by
    have : M + 1 ≤ 2 ^ 24 := hM2
    exact_mod_cast this
  set v := (M : ℝ) * s with hvM
  have hv0 : 0 < v := by positivity
  obtain ⟨t1, -⟩ := atan_small hv0.le hv
  have t2 := arctan_lt_self hv0
  set T := arctan v
  have hT : 0 < T := arctan_pos.2 hv0
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 24 := by
    calc v ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hv3 : v ^ 3 * (4 / 10) ≤ v * (4 / 10) / 2 ^ 24 := by
    calc v ^ 3 * (4 / 10) = v * (4 / 10) * v ^ 2 := by ring
      _ ≤ v * (4 / 10) * (1 / 2 ^ 24) := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _ = _ := by ring
  have hb : atanfB T ≤ v / 2 ^ 47 := by
    unfold atanfB
    rw [abs_of_pos hT, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [t2, hT]
  have hb0 : 0 ≤ atanfB T := by unfold atanfB; positivity
  have hvb : v ≤ 2 ^ 24 * s - s := by simp only [v]; nlinarith only [hMr2, hs0]
  have hbV : atanfB T ≤ T / 2 ^ 30 := by
    unfold atanfB
    rw [abs_of_pos hT, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hT]
  unfold GoodAt
  rcases lt_or_eq_of_le hM1 with hM | hM
  · -- `T` in the binade of `v`, within `0.4·s + v/2^47` of it
    have hMr : (2 : ℝ) ^ 23 + 1 ≤ M := by
      have : 2 ^ 23 + 1 ≤ M := hM
      exact_mod_cast this
    have h2 : v * (4 / 10) / 2 ^ 24 ≤ s * (4 / 10) := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith only [hvb, hs0]
    have h3 : v / 2 ^ 47 ≤ s / 2 ^ 20 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hvb, hs0]
    refine good_of_near (KB := KB) (by omega) ?_ (by rw [hK1]; linarith only [t2, hvb, hs0])
      hb0 hbV (N := M) fun z hz => ?_
    · rw [hKs]
      have : 2 ^ 23 * s + s ≤ v := by simp only [v]; nlinarith only [hMr, hs0]
      linarith only [t1, hv3, h2, this, hs0]
    · rw [← hs, ← hvM, abs_lt]
      rcases hz with rfl | rfl <;> constructor <;>
        linarith only [t1, t2, hv3, h2, h3, hb, hb0, hs0]
  · -- `v = 2^KB`: `T` just below it, within `0.2·s + v/2^47`
    have hvK : v = 2 ^ KB := by rw [hKs, hvM, ← hM]; push_cast; ring
    have hv23 : v = 2 ^ 23 * s := by rw [hvK, hKs]
    have h2 : v * (4 / 10) / 2 ^ 24 ≤ s * (2 / 10) := by rw [hv23]; ring_nf; rfl
    have h3 : v / 2 ^ 47 ≤ s / 2 ^ 20 := by
      rw [hv23, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hs0]
    have hn : ∀ z, (z = T - atanfB T ∨ z = T + atanfB T) → |z - v| < s / 4 := by
      intro z hz
      rw [abs_lt]
      rcases hz with rfl | rfl <;> constructor <;>
        linarith only [t1, t2, hv3, h2, h3, hb, hb0, hs0]
    have hKm : (2 : ℝ) ^ (KB - 1) = 2 ^ 22 * s := by
      rw [zpow_sub₀ (by norm_num), hKs]; norm_num; ring
    have hlo : (2 : ℝ) ^ (KB - 1) ≤ T := by
      rw [hKm]; linarith only [t1, hv3, h2, hv23, hs0]
    rcases eq_or_lt_of_le hKB with hK | hK
    · -- `KB = -126`: the binade below is subnormal, with the same ulp
      have hu : ulpE (KB - 1) = ulpE KB := by unfold ulpE; omega
      refine good_of_near (KB := KB - 1) (by omega) hlo (by rw [sub_add_cancel, ← hvK]; exact t2)
        hb0 hbV (N := 2 ^ 23) fun z hz => ?_
      rw [hu, ← hs]
      have : ((2 ^ 23 : ℕ) : ℝ) * s = v := by rw [hvM, ← hM]
      rw [this]
      have := hn z hz
      linarith only [this, hs0]
    · have hu : (2 : ℝ) ^ ulpE (KB - 1) = s / 2 := by
        rw [hs, show ulpE (KB - 1) = ulpE KB - 1 by unfold ulpE; omega, zpow_sub₀ (by norm_num)]
        norm_num
      refine good_of_near (KB := KB - 1) (by omega) hlo (by rw [sub_add_cancel, ← hvK]; exact t2)
        hb0 hbV (N := 2 ^ 24) fun z hz => ?_
      rw [hu]
      have : ((2 ^ 24 : ℕ) : ℝ) * (s / 2) = v := by rw [hvM, ← hM]; push_cast; ring
      rw [this]
      have := hn z hz
      linarith only [this, hs0]

/-- A subnormal binary32 `v = F·2^-149`: `arctan v ± b` round to `v`. -/
private theorem atan_small_sub {F : ℕ} (hF : F < 2 ^ 23) {K : ℤ} (hK : K = -149) :
    GoodAt (F * 2 ^ K) := by
  set s : ℝ := 2 ^ K with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hs1 : s ≤ 1 / 2 ^ 43 := by
    have : (2 : ℝ) ^ K ≤ 2 ^ (-(43 : ℕ) : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_neg, zpow_natCast] at this
    simpa using this
  have hFr : (F : ℝ) + 1 ≤ 2 ^ 23 := by
    have : F + 1 ≤ 2 ^ 23 := hF
    exact_mod_cast this
  set v := (F : ℝ) * s
  have hv0 : 0 ≤ v := by positivity
  have hvs : v ≤ 2 ^ 23 * s := by simp only [v]; nlinarith only [hFr, hs0]
  have hv1 : v ≤ 1 / 2 ^ 20 := by
    calc v ≤ 2 ^ 23 * s := hvs
      _ ≤ 2 ^ 23 * (1 / 2 ^ 43) := by gcongr
      _ = _ := by norm_num
  obtain ⟨t1, t2⟩ := atan_small hv0 (by linarith only [hv1])
  have hT0 : 0 ≤ arctan v := arctan_nonneg.2 hv0
  have hv3 : v ^ 3 * (4 / 10) ≤ s / 2 ^ 8 := by
    have h2 : v ^ 2 ≤ 1 / 2 ^ 40 := by
      calc v ^ 2 ≤ (1 / 2 ^ 20) ^ 2 := by gcongr
        _ = _ := by norm_num
    have : v ^ 3 * (4 / 10) = v * v ^ 2 * (4 / 10) := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith only [h2, hv0, hvs, hs0]
  have hb : atanfB (arctan v) ≤ s / 2 ^ 8 := by
    unfold atanfB
    rw [abs_of_nonneg hT0, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hT0, t2, hvs, hs0]
  have hb0 : 0 ≤ atanfB (arctan v) := by unfold atanfB; positivity
  have hg : OnGrid (((F : ℤ) : ℝ) * 2 ^ K) :=
    onGrid_of_int_le _ _ (by rw [Int.abs_natCast]; omega) (by omega)
  have hr : ∀ z, |z - v| < s / 2 → Model.roundAt fmt z = v := fun z hz => by
    have := roundAt_eq_of_near (roundAt_mul_of_le z (K := K) (by omega)) hg (by push_cast; exact hz)
    simpa using this
  unfold GoodAt
  rw [hr, hr] <;> rw [abs_lt] <;> constructor <;> linarith only [t1, t2, hv3, hb, hb0, hs0]

/-- **`0 ≤ x < 2^-12`**: `arctan x ± b` round to `x`. -/
theorem good_small_atan (x : Binary32) (hx : Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x ≤ 115 * 2 ^ 23) : GoodAt (val x) := by
  rcases small_word x hx hw with ⟨F, hF, K, hK, hv⟩ | ⟨M, KB, hM1, hM2, hKB, hle, hv⟩
  · rw [hv]; exact atan_small_sub hF hK
  · rw [hv]; exact atan_small_normal hM1 hM2 hKB hle

/-- **`x ≥ 2^26`**: `arctan x = π/2 - arctan(1/x)` lies within `2^-26 + 0.37·2^-23` of
`13176795·2^-23`, so `arctan x ± b` round to it. -/
theorem good_large {v : ℝ} (hv : 2 ^ 26 ≤ v) : GoodAt v := by
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hi0 : 0 < v⁻¹ := inv_pos.2 hv0
  have hi1 : v⁻¹ ≤ 1 / 2 ^ 26 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hv
  have ha := arctan_inv_of_pos hv0
  have a1 := arctan_pos.2 hi0
  have a2 := arctan_le_self hi0.le
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hF : arctan v = π / 2 - arctan v⁻¹ := by linarith only [ha]
  set F := arctan v
  have hFlo : π / 2 - 1 / 2 ^ 26 ≤ F := by linarith only [hF, a2, hi1]
  have hFhi : F < π / 2 := by linarith only [hF, a1]
  have hF0 : 0 < F := by linarith only [hFlo, h1]
  unfold GoodAt atanfB
  rw [abs_of_pos hF0]
  refine good_of_near (KB := 0) (by norm_num) (by norm_num; linarith only [hFlo, h1])
    (by norm_num; linarith only [hFhi, h2]) (by positivity) (by linarith only [hF0]) (N := 13176795) ?_
  have hu : (2 : ℝ) ^ ulpE 0 = 1 / 2 ^ 23 := by
    rw [show ulpE 0 = -23 by unfold ulpE; norm_num]; norm_num
  intro z hz
  rw [hu, abs_lt]
  rcases hz with rfl | rfl <;> constructor <;> norm_num <;>
    linarith only [hFlo, hFhi, h1, h2, hF0]

end Mathri.Atan.F32.CR
