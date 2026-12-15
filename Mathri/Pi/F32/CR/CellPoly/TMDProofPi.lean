/-
The statements of the axioms `Mathri.TMD.sinpif_cell` and `cospif_cell`, proved in the kernel
(`sinpif_cell_proved`, `cospif_cell_proved`).

A listed input lies in its listed cell, checked alone (`Mathri.Pi.F32.CR.CellPoly.near_sound`).
Every other input reduces to `±sin(πr)`, `r ∈ (0, 1/2)` (`cellSin`), or to `cos(πa)`,
`a ∈ [2^-14, 1/4)` (`cellCos`), as in `Mathri.Pi.F32.CR.TMDPi`:

* `r ≥ 2^-26`: a lane of `S k`; `a`: a lane of `C k`;
* `2^-126 ≤ r < 2^-26`: `πr` through `L`, scaled by a power of two; `sin(πr)` is `πr` within the
  margin;
* `r < 2^-126`: `πr = π·m·2^-149` through `D j`.

An input whose reduced argument is that of a listed input is listed (`dirOK`, `modeOK`,
`noHit23`), so a reduced argument of an input that is not listed is not listed either.

The default build keeps the axioms. The optional target `MathriTMD` builds this module and checks
it against them.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.TMD
import Mathri.Pi.F32.CR.CellPoly.CertReal
import Mathri.Pi.F32.CR.CellPoly.CertPi
import Mathri.Pi.F32.CR.CellPoly.CertNearSin
import Mathri.Pi.F32.CR.CellPoly.CertNearCos

@[expose] public section

namespace Mathri.Pi.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.TMD Mathri.LaneGeo Mathri.Pi.F32.CR FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## `sin(πr)`, `0 < r < 1/2` -/

/-- **`sin(πr)`, `2^-26 ≤ r < 1/2`**, through a lane of `S k`. -/
private theorem cellSin_lane {r : ℝ} (hg : OnGrid r) (h1 : 1 / 2 ^ 26 ≤ r) (h2 : r < 1 / 2)
    (hnh : ∀ p ∈ CertPi.sinNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 49) (sin (π * r)) := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
  have hEl : -26 ≤ E := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-26 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
    exact absurd (hE2.trans_le (this.trans e.le)) (not_lt.2 h1)
  have hEh : E ≤ -2 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (-1 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    exact absurd (lt_of_le_of_lt (this.trans hE1) h2) (by rw [e]; exact lt_irrefl _)
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, E = -(k : ℤ) := ⟨(-E).toNat, by omega⟩
  have hk1 : 2 ≤ k := by omega
  have hk2 : k ≤ 26 := by omega
  obtain ⟨hok, hnb, hlen, hK⟩ := CertPi.S_ok k hk1 hk2
  set J := M - 2 ^ 23 with hJ
  have hrJ : r = (2 ^ 23 + J : ℕ) / 2 ^ (k + 23) := by
    rw [hM, show 2 ^ 23 + J = M by omega, hk, show -(k : ℤ) - 23 = -((k + 23 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hφ : phi0 true (k + 23) (2 ^ 23) + J * (π / 2 ^ (k + 23)) = π * r := by
    rw [hrJ]; unfold phi0; simp only [↓reduceIte]; push_cast; ring
  have hV0 : 0 < sin (π * r) := by have := sin_ge r hr.le h2.le; linarith only [this, hr]
  have hc := hok.cell (J := J) (by rw [hnb, hlen]; norm_num; omega)
    (fun hJh => by
      have := List.all_eq_true.1 hok.hard J hJh
      simp only [memR, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨p, hp, hpe⟩ := this
      apply hnh p hp
      rw [hrJ, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hpe)
    (by rw [hφ]; nlinarith only [h2, pi_pos]) (b := 1 / 2 ^ 49 * sin (π * r)) (by positivity)
    (by rw [hφ, hK]; norm_num)
  rw [hφ] at hc
  unfold CellV; rw [abs_of_pos hV0]; exact hc

/-- **`sin(πr)`, `2^-126 ≤ r < 2^-26`**: `πr` through `L`, scaled. -/
private theorem cellSin_L {r : ℝ} (hg : OnGrid r) (h1 : 1 / 2 ^ 126 ≤ r) (h2 : r < 1 / 2 ^ 26)
    (hnh : ∀ p ∈ CertPi.sinNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 49) (sin (π * r)) := by
  have hpi := pi_lt_d4
  have hpi3 := pi_gt_three
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
  have hEh : E ≤ -27 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (-26 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
    exact absurd (lt_of_le_of_lt (this.trans hE1) h2) (by rw [e]; exact lt_irrefl _)
  have hEl : -126 ≤ E := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
    exact absurd (hE2.trans_le (this.trans e.le)) (not_lt.2 h1)
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, E = 23 - (k : ℤ) := ⟨(23 - E).toNat, by omega⟩
  have hk1 : 50 ≤ k := by omega
  have hk2 : k ≤ 149 := by omega
  obtain ⟨hok, hK⟩ := CertPi.L_ok
  set J := M - 2 ^ 23 with hJ
  have hMJ : 2 ^ 23 + J = M := by omega
  have hrM : r = M / 2 ^ k := by
    rw [hM, hk, show (23 : ℤ) - k - 23 = -(k : ℤ) by ring, zpow_neg, zpow_natCast, div_eq_mul_inv]
  set X := π * ((M : ℝ) / 2 ^ 49) with hX
  have hv : tanV true 0 49 (2 ^ 23 + J) = X := by
    unfold tanV fTn; rw [hMJ]; simp; exact hX.symm
  have hM1' : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM1
  have hX1 : 3 / 2 ^ 26 ≤ X := by
    rw [hX, div_le_iff₀ (by positivity)]
    have : (3 : ℝ) * 2 ^ 23 ≤ π * M := by nlinarith only [hM1', hpi3]
    have e : π * ((M : ℝ) / 2 ^ 49) * 2 ^ 26 = π * M / 2 ^ 23 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith only [this]
  have hc := hok.cell (J := J) (by omega)
    (fun hJh => by
      have := List.all_eq_true.1 hok.hard J hJh
      simp only [List.all_eq_true, List.mem_range'_1, memR, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨p, hp, hpe⟩ := this k ⟨hk1, by omega⟩
      apply hnh p hp
      rw [hrM, ← hMJ, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hpe)
    (b := 2470 / 2 ^ 60 * tanV true 0 49 (2 ^ 23 + J)) (by rw [hv]; positivity)
    (by rw [hK]; norm_num)
  rw [hv] at hc
  -- scale by `2^(E+26)`
  have hτX : 2 ^ (E + 26) * X = π * r := by
    rw [hX, hrM]
    have : (2 : ℝ) ^ (E + 26) = 2 ^ 49 / 2 ^ k := by
      rw [hk, show (23 : ℤ) - k + 26 = 49 - k by ring, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
    rw [this]; field_simp
  have hτ0 : (0 : ℝ) < 2 ^ (E + 26) := zpow_pos (by norm_num) _
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
  have hs := cellAt_scale hc (by positivity)
    (by rw [e126]; nlinarith only [hX1]) (E + 26)
    (by
      rw [mul_sub, hτX, show 2 ^ (E + 26) * (2470 / 2 ^ 60 * X) = 2470 / 2 ^ 60 * (π * r) by
        rw [← hτX]; ring, e126]
      nlinarith only [h1, hpi3, hr])
  rw [hτX, show 2 ^ (E + 26) * (2470 / 2 ^ 60 * X) = 2470 / 2 ^ 60 * (π * r) by rw [← hτX]; ring] at hs
  -- `sin(πr)` against `πr`
  have hy0 : 0 ≤ π * r := by positivity
  have hyc : π * r ≤ 3.1416 / 2 ^ 26 := by
    have := mul_le_mul_of_nonneg_left h2.le pi_pos.le
    have e : π * (1 / 2 ^ 26) ≤ 3.1416 / 2 ^ 26 := by rw [mul_one_div]; gcongr
    linarith only [this, e]
  have slo := sin_lo hy0 hyc (by norm_num)
  have shi := sin_le hy0
  have hcst : ((3.1416 : ℝ) / 2 ^ 26) ^ 2 / 6 + (3.1416 / 2 ^ 26) ^ 3 / 16 ≤ 422 / 2 ^ 60 := by
    norm_num
  have hV0 : 0 < sin (π * r) := by
    have := sin_ge r hr.le (by linarith only [h2]); linarith only [this, hr]
  unfold CellV; rw [abs_of_pos hV0]
  refine cellAt_mono hs ?_ ?_
  · have := mul_le_mul_of_nonneg_right hcst hy0
    nlinarith only [slo, this, shi, hV0]
  · nlinarith only [shi, hV0]

/-- **`sin(πr)`, `0 < r < 2^-126`**: `πr = π·m·2^-149` through `D j`. -/
private theorem cellSin_D {r : ℝ} (hg : OnGrid r) (h0 : 0 < r) (h1 : r < 1 / 2 ^ 126)
    (hnh : ∀ p ∈ CertPi.sinNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 49) (sin (π * r)) := by
  have hpi := pi_lt_d4
  obtain ⟨m0, e0, hr, hm0, he0⟩ := hg
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r = m / 2 ^ 149 := by
    have hm0p : 0 < m0 := by
      by_contra hc; push Not at hc
      have : (m0 : ℝ) * 2 ^ e0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) (zpow_pos (by norm_num) _).le
      linarith only [this, hr, h0]
    refine ⟨m0.toNat * 2 ^ (e0 + 149).toNat, ?_⟩
    rw [hr]; push_cast
    have em : ((m0.toNat : ℕ) : ℝ) = m0 := by exact_mod_cast Int.toNat_of_nonneg hm0p.le
    rw [em, mul_div_assoc, ← zpow_natCast, ← zpow_natCast (2 : ℝ) 149, ← zpow_sub₀ (by norm_num),
      Int.toNat_of_nonneg (by omega)]
    congr 2; ring
  have hm1 : 1 ≤ m := by
    by_contra hc; push Not at hc
    have : m = 0 := by omega
    rw [this] at hm; rw [hm] at h0; norm_num at h0
  have hm22 : m < 2 ^ 23 := by
    have hmr : (m : ℝ) = r * 2 ^ 149 := by rw [hm]; field_simp
    have : (m : ℝ) < 2 ^ 23 := by
      have h := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 ^ 149)
      rw [hmr]; norm_num at h ⊢; linarith only [h]
    exact_mod_cast this
  set j := Nat.log 2 m with hj
  have hj1 : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hj2 : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hj21 : j ≤ 22 := by
    by_contra hc; push Not at hc
    have : 2 ^ 23 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hc
    omega
  obtain ⟨hok, hK⟩ := CertPi.D_ok j hj21
  set J := m - 2 ^ j with hJ
  have hmJ : 2 ^ j + J = m := by omega
  have hv : tanV true (123 - j) (26 + j) (2 ^ j + J) = π * r := by
    unfold tanV fTn; rw [hmJ, hm]; simp only [↓reduceIte]
    rw [show (2 : ℝ) ^ 149 = 2 ^ (26 + j) * 2 ^ (123 - j) by rw [← pow_add]; congr 1; omega]
    field_simp
  have hc := hok.cell (J := J) (by rw [pow_succ] at hj2; omega)
    (fun hJh => by
      have := List.all_eq_true.1 hok.hard J hJh
      simp only [memR, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨p, hp, hpe⟩ := this
      apply hnh p hp
      rw [hm, ← hmJ, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hpe)
    (b := 2049 / 2 ^ 60 * tanV true (123 - j) (26 + j) (2 ^ j + J)) (by rw [hv]; positivity)
    (by rw [hK]; norm_num)
  rw [hv] at hc
  have hy0 : 0 ≤ π * r := by positivity
  have hyc : π * r ≤ 3.1416 / 2 ^ 126 := by
    have := mul_le_mul_of_nonneg_left h1.le pi_pos.le
    have e : π * (1 / 2 ^ 126) ≤ 3.1416 / 2 ^ 126 := by rw [mul_one_div]; gcongr
    linarith only [this, e]
  have slo := sin_lo hy0 hyc (by norm_num)
  have shi := sin_le hy0
  have hcst : ((3.1416 : ℝ) / 2 ^ 126) ^ 2 / 6 + (3.1416 / 2 ^ 126) ^ 3 / 16 ≤ 1 / 2 ^ 60 := by
    norm_num
  have hV0 : 0 < sin (π * r) := by
    have := sin_ge r h0.le (by linarith only [h1]); linarith only [this, h0]
  unfold CellV; rw [abs_of_pos hV0]
  refine cellAt_mono hc ?_ ?_
  · have := mul_le_mul_of_nonneg_right hcst hy0
    nlinarith only [slo, this, shi, hV0]
  · nlinarith only [shi, hV0]

/-- **`sin(πr)`, `0 < r < 1/2`.** -/
private theorem cellSin {r : ℝ} (hg : OnGrid r) (h0 : 0 < r) (h2 : r < 1 / 2)
    (hnh : ∀ p ∈ CertPi.sinNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 49) (sin (π * r)) := by
  rcases le_or_gt (1 / 2 ^ 26) r with h1 | h1
  · exact cellSin_lane hg h1 h2 hnh
  rcases le_or_gt (1 / 2 ^ 126) r with h3 | h3
  · exact cellSin_L hg h3 h1 hnh
  · exact cellSin_D hg h0 h3 hnh

/-! ## `cos(πa)`, `2^-14 ≤ a < 1/4` -/

/-- **`cos(πa)`, `2^-14 ≤ a < 1/4`**, through a lane of `C k`. -/
private theorem cellCos {a : ℝ} (hg : OnGrid a) (h1 : 1 / 2 ^ 14 ≤ a) (h2 : a < 1 / 4)
    (hnh : ∀ p ∈ CertPi.cosNearA, a ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 49) (cos (π * a)) := by
  have hpb := pi_lt_d4
  have hc1 := one_sub_sq_div_two_le_cos (x := π * a)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h1
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow ha (by norm_num : (1 : ℝ) < 2)
  have hEl : -14 ≤ E := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-14 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-14 : ℤ) = 1 / 2 ^ 14 := by norm_num
    exact absurd (hE2.trans_le (this.trans e.le)) (not_lt.2 h1)
  have hEh : E ≤ -3 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (-2 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    exact absurd (lt_of_le_of_lt (this.trans hE1) h2) (by rw [e]; exact lt_irrefl _)
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, E = -(k : ℤ) := ⟨(-E).toNat, by omega⟩
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 14 := by omega
  obtain ⟨hok, hnb, hlen, hK⟩ := CertPi.C_ok k hk1 hk2
  set J := 2 ^ 24 - 1 - M with hJ
  have hMJ : 2 ^ 24 - 1 - J = M := by omega
  have haM : a = M / 2 ^ (k + 23) := by
    rw [hM, hk, show -(k : ℤ) - 23 = -((k + 23 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      div_eq_mul_inv]
  have hJr : (J : ℝ) = 16777215 - M := by
    rw [hJ, Nat.cast_sub (by omega)]; norm_num
  have hφ : phi0 false (k + 23) (2 ^ 24 - 1) + J * (π / 2 ^ (k + 23)) = π / 2 - π * a := by
    rw [haM]; unfold phi0; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hJr]; norm_num; ring
  have hcl : 1 / 2 ≤ cos (π * a) := by
    have : π * a ≤ 3.15 / 4 := by nlinarith only [h2, hpb, ha, pi_pos]
    nlinarith only [hc1, this, mul_pos pi_pos ha]
  have hc := hok.cell (J := J) (by rw [hnb, hlen]; norm_num; omega)
    (fun hJh => by
      have := List.all_eq_true.1 hok.hard J hJh
      simp only [memR, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨p, hp, hpe⟩ := this
      rw [hMJ] at hpe
      apply hnh p hp
      rw [haM, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hpe)
    (by rw [hφ]; nlinarith only [ha, pi_pos]) (b := 1 / 2 ^ 49 * cos (π * a)) (by positivity)
    (by rw [hφ, sin_pi_div_two_sub, hK]; norm_num)
  rw [hφ, sin_pi_div_two_sub] at hc
  unfold CellV; rw [abs_of_pos (by linarith only [hcl])]; exact hc

/-- `sin(π·m·2^-23)`, `0 < m < 2^22`. -/
private theorem cellR {m : ℕ} (h0 : 0 < m) (h1 : m < 2 ^ 22) :
    CellV (1 / 2 ^ 49) (sin (π * (m / 2 ^ 23))) := by
  have hm : (m : ℝ) < 2 ^ 22 := by exact_mod_cast h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h0
  exact cellSin (onGrid_frac (by omega) (by norm_num)) (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; linarith only [hm])
    (fun p hp => noHit23_ne CertPi.sin_hit23 hp m)

/-- **`sin(π·m·2^-23)`**, `m·2^-22` no integer. -/
private theorem sin_mult {m : ℕ} (hm : m % 2 ^ 22 ≠ 0) : CellV (1 / 2 ^ 49) (sin (π * (m / 2 ^ 23))) := by
  have e : π * ((m : ℝ) / 2 ^ 23) =
      π * ((m % 2 ^ 24 : ℕ) / 2 ^ 23) + (m / 2 ^ 24 : ℕ) * (2 * π) := by
    have : (m : ℝ) = (m % 2 ^ 24 : ℕ) + 2 ^ 24 * (m / 2 ^ 24 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div m (2 ^ 24)).symm
    rw [this]; ring
  rw [e, sin_add_nat_mul_two_pi]
  have htm : m % 2 ^ 24 % 2 ^ 22 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]; exact hm
  have ht24 : m % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by norm_num)
  generalize m % 2 ^ 24 = t at htm ht24
  rcases (by omega : t < 2 ^ 22 ∨ (2 ^ 22 < t ∧ t < 2 ^ 23) ∨
      (2 ^ 23 < t ∧ t < 2 ^ 23 + 2 ^ 22) ∨ 2 ^ 23 + 2 ^ 22 < t) with h | h | h | h
  · exact cellR (by omega) h
  · have c : ((2 ^ 23 - t : ℕ) : ℝ) = 2 ^ 23 - t := by rw [Nat.cast_sub h.2.le]; norm_num
    rw [show π * ((t : ℝ) / 2 ^ 23) = π - π * (((2 ^ 23 - t : ℕ) : ℝ) / 2 ^ 23) by rw [c]; ring,
      sin_pi_sub]
    exact cellR (by omega) (by omega)
  · have c : ((t - 2 ^ 23 : ℕ) : ℝ) = t - 2 ^ 23 := by rw [Nat.cast_sub h.1.le]; norm_num
    rw [show π * ((t : ℝ) / 2 ^ 23) = π * (((t - 2 ^ 23 : ℕ) : ℝ) / 2 ^ 23) + π by rw [c]; ring,
      sin_add_pi]
    exact (cellR (by omega) (by omega)).neg
  · have c : ((2 ^ 24 - t : ℕ) : ℝ) = 2 ^ 24 - t := by rw [Nat.cast_sub ht24.le]; norm_num
    rw [show π * ((t : ℝ) / 2 ^ 23) = 2 * π - π * (((2 ^ 24 - t : ℕ) : ℝ) / 2 ^ 23) by
      rw [c]; ring, sin_two_pi_sub]
    exact (cellR (by omega) (by omega)).neg

/-- `2·a` no integer, for `a = m·2^-23`: `m·2^-22` no integer. -/
private theorem mod22 {a : ℝ} {m : ℕ} (hm : a = m / 2 ^ 23) (hq : ∀ k : ℤ, (2 : ℕ) * a ≠ k) :
    m % 2 ^ 22 ≠ 0 := fun h => hq (m / 2 ^ 22 : ℕ) (by
  have hj : m = 2 ^ 22 * (m / 2 ^ 22) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
  have hj' : (m : ℝ) = 2 ^ 22 * ((m / 2 ^ 22 : ℕ) : ℝ) := by exact_mod_cast hj
  rw [hm, Int.cast_natCast, hj']; push_cast; field_simp)

/-! ## Inputs -/

set_option maxRecDepth 4000 in
/-- **`sinpi`**, every input that is not listed. -/
private theorem sinpi_cell (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x)
    (hq : ∀ k : ℤ, (2 : ℕ) * val x ≠ k)
    (hl : sinpifCellNear.lookup (ExecFloat.Binary.toNatBits x) = none) :
    CellV (1 / 2 ^ 49) (sin (π * val x)) := by
  have hg := onGrid_val hx
  have hnS : ¬ (sinpifCellNear.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
    rw [hl]; simp
  rcases lt_or_ge (val x) (1 / 2) with h1 | h1
  · exact cellSin hg h0 h1 (fun p hp he => hnS (dir_hit CertPi.sin_dir x hx h0 hp he))
  rcases lt_or_ge (val x) 1 with h2 | h2
  · obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 24 (by norm_num; linarith only [h1])
      (by norm_num; linarith only [h2])
    have hM1' : 2 ^ 23 < M := by
      by_contra hc
      have : M = 2 ^ 23 := by omega
      exact hq 1 (by rw [hM, this]; norm_num)
    have c : ((2 ^ 24 - M : ℕ) : ℝ) = 2 ^ 24 - M := by rw [Nat.cast_sub hM2.le]; norm_num
    have hr : ((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24 = 1 - val x := by rw [c, hM]; field_simp
    have hMr : (2 : ℝ) ^ 23 < M := by exact_mod_cast hM1'
    rw [show π * val x = π - π * (((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24) by rw [hr]; ring, sin_pi_sub]
    refine cellSin (onGrid_frac (by omega) (by norm_num)) (by rw [hr]; linarith only [h2])
      (by
        have e : (1 : ℝ) / 2 * 2 ^ 24 = 2 ^ 23 := by norm_num
        have hvx : 1 / 2 < val x := by
          rw [hM, lt_div_iff₀ (by positivity)]; linarith only [hMr, e]
        rw [hr]; linarith only [hvx]) ?_
    intro p hp he
    refine hnS (mode_hit CertPi.sin_mode x hx h0 hM hM1 hM2 hp ?_)
    rw [← hM, ← he, hr]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · obtain ⟨m, hm⟩ := int_mult hg h2
    rw [hm]
    exact sin_mult (mod22 hm hq)

set_option maxRecDepth 4000 in
/-- **`cospi`**, every input `a ≥ 2^-14` that is not listed. -/
private theorem cospi_cell (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x) (h14 : 2 ^ (-14 : ℤ) ≤ val x)
    (hq : ∀ k : ℤ, (2 : ℕ) * val x ≠ k)
    (hl : cospifCellNear.lookup (ExecFloat.Binary.toNatBits x) = none) :
    CellV (1 / 2 ^ 49) (cos (π * val x)) := by
  have hg := onGrid_val hx
  have hnS : ¬ (cospifCellNear.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
    rw [hl]; simp
  rcases lt_or_ge (val x) (1 / 4) with h1 | h1
  · exact cellCos hg (by rwa [show (2 : ℝ) ^ (-14 : ℤ) = 1 / 2 ^ 14 by norm_num] at h14) h1
      (fun p hp he => hnS (dir_hit CertPi.cos_dir x hx h0 hp he))
  rcases lt_or_ge (val x) (1 / 2) with h2 | h2
  · -- `r = 1/2 - a`
    obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 25 (by norm_num; linarith only [h1])
      (by norm_num; linarith only [h2])
    have c : ((2 ^ 24 - M : ℕ) : ℝ) = 2 ^ 24 - M := by rw [Nat.cast_sub hM2.le]; norm_num
    have hr : ((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 25 = 1 / 2 - val x := by rw [c, hM]; field_simp
    rw [show π * val x = π / 2 - π * (((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 25) by rw [hr]; ring,
      cos_pi_div_two_sub]
    refine cellSin (onGrid_frac (by omega) (by norm_num)) (by rw [hr]; linarith only [h2])
      (by rw [hr]; linarith only [h1]) ?_
    intro p hp he
    refine hnS (mode_hit CertPi.cos_mode1 x hx h0 hM hM1 hM2 hp ?_)
    rw [← hM, ← he, hr]; norm_num
  rcases lt_or_ge (val x) 1 with h3 | h3
  · -- `r = a - 1/2`
    obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 24 (by norm_num; linarith only [h2])
      (by norm_num; linarith only [h3])
    have hM1' : 2 ^ 23 < M := by
      by_contra hc
      have : M = 2 ^ 23 := by omega
      exact hq 1 (by rw [hM, this]; norm_num)
    have hMr : (2 : ℝ) ^ 23 < M := by exact_mod_cast hM1'
    have c : ((M - 2 ^ 23 : ℕ) : ℝ) = M - 2 ^ 23 := by rw [Nat.cast_sub hM1]; norm_num
    have hr : ((M - 2 ^ 23 : ℕ) : ℝ) / 2 ^ 24 = val x - 1 / 2 := by rw [c, hM]; field_simp
    rw [show π * val x = π * (((M - 2 ^ 23 : ℕ) : ℝ) / 2 ^ 24) + π / 2 by rw [hr]; ring,
      cos_add_pi_div_two]
    refine CellV.neg (cellSin (onGrid_frac (by omega) (by norm_num))
      (by rw [hr, hM, sub_pos, lt_div_iff₀ (by positivity)]; linarith only [hMr])
      (by rw [hr]; linarith only [h3]) ?_)
    intro p hp he
    refine hnS (mode_hit CertPi.cos_mode2 x hx h0 hM hM1 hM2 hp ?_)
    rw [← hM, ← he, hr]; norm_num
  · -- `cos(πa) = sin(π(a + 1/2))`
    obtain ⟨m, hm⟩ := int_mult hg h3
    rw [← sin_add_pi_div_two,
      show π * val x + π / 2 = π * (((m + 2 ^ 22 : ℕ) : ℝ) / 2 ^ 23) by rw [hm]; push_cast; ring]
    refine sin_mult ?_
    have := mod22 hm hq
    omega

end Mathri.Pi.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.Pi.F32.CR.CellPoly _root_.Real

/-- **The statement of the axiom `sinpif_cell`, proved**, with no axiom beyond Lean's. -/
theorem sinpif_cell_proved : PifCell (fun v => sin (π * v)) 0 (2 ^ 22) 2 sinpifCellNear := by
  intro x hx h0 _ _ hq
  split
  · rename_i n hn
    exact near_sound CertNearSin.near_ok x hn
  · rename_i hn
    have := sinpi_cell x hx h0 hq hn
    unfold CellV CellAt at this
    simpa only [pifCellB] using this

/-- **The statement of the axiom `cospif_cell`, proved**, with no axiom beyond Lean's. -/
theorem cospif_cell_proved : PifCell (fun v => cos (π * v)) (2 ^ (-14 : ℤ)) (2 ^ 22) 2
    cospifCellNear := by
  intro x hx h0 h14 _ hq
  split
  · rename_i n hn
    exact near_sound CertNearCos.near_ok x hn
  · rename_i hn
    have := cospi_cell x hx h0 h14 hq hn
    unfold CellV CellAt at this
    simpa only [pifCellB] using this

end Mathri.TMD
