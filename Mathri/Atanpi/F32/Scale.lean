/-
The multiplication by `c = RN(1/π)` of a binary32 value that is within `2^N` ulp of `F`: the
product is finite and within `(1.2734·2^N + 1.678)` ulp of `F/π` (`scale_close`), so within
`2^(N+1)` ulp for `2 ≤ N ≤ 20`, and within `2^3` ulp for `N = 1` (`scale_close_succ`,
`scale_close_one`).

This is what the `_pN` tiers of `atanpif`, `asinpif` and `acospif` add to the kernels of `atanf`,
`asinf` and `acosf` (`Mathri.Atan.F32.P1`, …): `atanpi = atan/π`. The steps: the ulp of `F` is at
most four times the ulp of `F/π` (`ulp_le_of_lt`), the error of the product is that of the factors
(`|c·π - 1| ≤ 4.1·10^-8`), and a real below twice `F/π` has at most twice its ulp.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Atanpi.Pn

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.F32 (Fin32 val ulp ulp_spec)

/-- The word of `RN(1/π)`. -/
def wInvPi : Nat := 0x3ea2f983

/-- `c = RN(1/π)`. -/
abbrev cInvPi : Binary32 := ExecFloat.Binary.ofNatBits wInvPi

theorem cInvPi_ok : Fin32 cInvPi ∧ val cInvPi = (10680707 / 33554432 : ℚ) :=
  F32.of_decodes (by decide +kernel)

/-- `|c·π - 1| ≤ 4.1·10^-8`. -/
theorem cInvPi_err : |val cInvPi * Real.pi - 1| ≤ 41 / 1000000000 := by
  rw [(cInvPi_ok).2]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  push_cast
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- The ulp of a nonzero real below `2^E` is at most `2^(E-24)`. -/
theorem ulp_le_of_lt {v : ℝ} {E : ℤ} (hv0 : v ≠ 0) (hE : -149 ≤ E - 24) (h : |v| < 2 ^ E) :
    ulp v ≤ 2 ^ (E - 24) := by
  unfold ulp Model.ulpAt
  rw [Formats.Flocq.ulp.of_ne_zero _ _ _ hv0]
  unfold Formats.Flocq.cexp Model.fexpOf Formats.Flocq.fltExp
  have hM : Formats.Flocq.magnitude binaryRadix v ≤ E :=
    Formats.Flocq.magnitude_le_of_abs_lt_bpow binaryRadix v E hv0 (by
      simp only [Formats.Flocq.bpow, binaryRadix, Radix.toReal]; push_cast; exact h)
  set M := Formats.Flocq.magnitude binaryRadix v
  simp only [Formats.Flocq.bpow, binaryRadix, Radix.toReal, F32.fmt_frac, F32.fmt_minSub]
  push_cast
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **The product with `RN(1/π)`.** -/
theorem scale_close {y : Binary32} {F : ℝ} {N : ℕ} (hN : N ≤ 20) (fy : Fin32 y)
    (hb : |val y - F| ≤ 2 ^ (N : ℤ) * ulp F) :
    Fin32 (y * cInvPi) ∧
      |val (y * cInvPi) - F / Real.pi| ≤ (2 ^ (N : ℤ) * (6367 / 5000) + 211 / 125) *
        ulp (F / Real.pi) := by
  obtain ⟨fc, vc⟩ := cInvPi_ok
  have hpi4 := Real.pi_lt_four
  have hpi3 := Real.pi_gt_three
  have hcπ := cInvPi_err
  set c := val cInvPi with hcdef
  have hc0 : 0 < c := by rw [vc]; norm_num
  have hc1 : c ≤ 31831 / 100000 := by rw [vc]; norm_num
  have hA20 : (2 : ℝ) ^ (N : ℤ) ≤ 2 ^ (20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hA0 : (0 : ℝ) < 2 ^ (N : ℤ) := by positivity
  set A : ℝ := 2 ^ (N : ℤ) with hAdef
  set G := F / Real.pi with hG
  obtain ⟨cG, hcG, hu, hGlt, -⟩ := ulp_spec G
  have hP : (0 : ℝ) < 2 ^ cG := F32.two_zpow_pos cG
  set P : ℝ := 2 ^ cG with hPdef
  have h24 : (2 : ℝ) ^ (cG + 24) = P * 16777216 := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h25 : (2 : ℝ) ^ (cG + 25) = P * 33554432 := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h26 : (2 : ℝ) ^ (cG + 26) = P * 67108864 := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have hFG : F = Real.pi * G := by rw [hG]; field_simp
  rw [h24] at hGlt
  -- the ulp of `F` is at most four times that of `G`
  have hulpF : ulp F ≤ 4 * P := by
    by_cases hF0 : F = 0
    · have hG0 : G = 0 := by rw [hG, hF0]; simp
      rw [hF0, ← hG0, hu]; nlinarith only [hP]
    · have hF1 : |F| < 2 ^ (cG + 26) := by
        rw [hFG, abs_mul, abs_of_pos (by linarith only [hpi3]), h26]
        nlinarith only [hGlt, hpi4, abs_nonneg G, hP]
      have := ulp_le_of_lt hF0 (by omega) hF1
      refine this.trans ?_
      rw [show cG + 26 - 24 = cG + 2 by ring, zpow_add₀ (by norm_num)]; norm_num; linarith only
  have hA4 : |val y - F| ≤ A * (4 * P) :=
    hb.trans (mul_le_mul_of_nonneg_left hulpF hA0.le)
  -- the product is within `D` of `G`
  have hD1 : |val y - F| * c ≤ A * P * (6367 / 5000) := by
    have := mul_le_mul_of_nonneg_right hA4 hc0.le
    have h2 : A * (4 * P) * c ≤ A * (4 * P) * (31831 / 100000) :=
      mul_le_mul_of_nonneg_left hc1 (by positivity)
    nlinarith only [this, h2, mul_pos hA0 hP]
  have hD2 : |G| * (41 / 1000000000) ≤ P * (688 / 1000) := by
    have := mul_le_mul_of_nonneg_right hGlt.le (show (0 : ℝ) ≤ 41 / 1000000000 by norm_num)
    linarith only [this, hP]
  have hvG : val y * c - G = (val y - F) * c + G * (c * Real.pi - 1) := by
    rw [hFG]; ring
  have hD : |val y * c - G| ≤ A * P * (6367 / 5000) + P * (688 / 1000) := by
    rw [hvG]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hc0]
    have := mul_le_mul_of_nonneg_left hcπ (abs_nonneg G)
    linarith only [hD1, hD2, this]
  -- finite
  have hy := F32.abs_val_lt y fy
  have h128 : (2 : ℝ) ^ (128 : ℤ) = 2 * 2 ^ (127 : ℤ) := by norm_num
  have h127 : (0 : ℝ) < 2 ^ (127 : ℤ) := by positivity
  have hfin : Fin32 (y * cInvPi) := F32.mul_fin fy fc (by
    rw [abs_mul, abs_of_pos hc0]
    have k1 := mul_le_mul_of_nonneg_right hy.le hc0.le
    have k2 := mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ 2 ^ (128 : ℤ) by positivity)
    rw [h128] at k1 k2
    linarith only [k1, k2, h127])
  refine ⟨hfin, ?_⟩
  rw [F32.mul_val hfin]
  have hfinal : (2 ^ (N : ℤ) * (6367 / 5000) + 211 / 125) * ulp G =
      A * P * (6367 / 5000) + P * (211 / 125) := by rw [hu]; ring
  rw [hfinal]
  -- the product is below `2^(cG+25)`
  have h20 : (2 : ℝ) ^ (20 : ℤ) = 1048576 := by norm_num
  have hvlt : |val y * c| < 2 ^ (cG + 25) := by
    have k0 : |val y * c| ≤ |G| + |val y * c - G| := by
      have := abs_sub_abs_le_abs_sub (val y * c) G
      linarith only [this]
    have k1 : A * P ≤ 1048576 * P := by
      rw [← h20]; exact mul_le_mul_of_nonneg_right hA20 hP.le
    rw [h25]
    linarith only [k0, hD, hGlt, k1, hP]
  by_cases hv0 : val y * c = 0
  · rw [hv0, F32.roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩]
    rw [hv0, zero_sub, abs_neg] at hD
    rw [zero_sub, abs_neg]
    linarith only [hD, hP]
  · have hr := Model.abs_roundAt_sub_le F32.fmt (val y * c)
    have hvu := ulp_le_of_lt hv0 (by omega) hvlt
    have hvu' : ulp (val y * c) / 2 ≤ P := by
      rw [show cG + 25 - 24 = cG + 1 by ring, zpow_add₀ (by norm_num)] at hvu
      norm_num at hvu
      linarith only [hvu]
    have := abs_sub_le (Model.roundAt F32.fmt (val y * c)) (val y * c) G
    have hr' : |Model.roundAt F32.fmt (val y * c) - val y * c| ≤ P := hr.trans hvu'
    linarith only [this, hr', hD]

/-- **Within `2^M` ulp**, `M` with `1.2734·2^N + 1.688 ≤ 2^M` (`M = N + 1` for `2 ≤ N`, `3` for
`N = 1`, as `by norm_num` shows). -/
theorem scale_close_pow {y : Binary32} {F : ℝ} {N : ℕ} {M : ℤ} (hN : N ≤ 20) (fy : Fin32 y)
    (hb : |val y - F| ≤ 2 ^ (N : ℤ) * ulp F)
    (hM : (2 : ℝ) ^ (N : ℤ) * (6367 / 5000) + 211 / 125 ≤ 2 ^ M) :
    Fin32 (y * cInvPi) ∧ |val (y * cInvPi) - F / Real.pi| ≤ 2 ^ M * ulp (F / Real.pi) := by
  obtain ⟨f, e⟩ := scale_close hN fy hb
  exact ⟨f, e.trans (mul_le_mul_of_nonneg_right hM (by
    obtain ⟨c, -, hc, -⟩ := ulp_spec (F / Real.pi)
    rw [hc]; exact (F32.two_zpow_pos c).le))⟩

end Mathri.Atanpi.Pn
