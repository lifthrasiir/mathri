/-
The statement of the axiom `Mathri.TMD.tanpif_cell`, proved in the kernel (`tanpif_cell_proved`).

A listed input lies in its listed cell, checked alone (`Mathri.Pi.F32.CR.CellPoly.near_sound`).
Every other input reduces to `±tan(πr)`, `r ∈ (0, 1/2)`, `r ≠ 1/4` (`cellTan`), as in
`Mathri.Pi.F32.CR.TMDTan`:

* `2^-29 ≤ r < 1/4`: a lane of `T k`;
* `1/4 < r < 1/2`, `r = 1/2 - m·2^-25`: a lane of `P k`, or the cell `m < 64`; the lanes hold
  `tan(πr)/2^e0`, and the cells scale with `2^e0`;
* `2^-126 ≤ r < 2^-29`: `πr` through `L`, scaled by a power of two; `tan(πr)` is `πr` within the
  margin (`Mathri.Pi.F32.CR.tan_cube`);
* `r < 2^-126`: `πr = π·m·2^-149` through `D j`.

An input whose reduced argument is that of a listed input is listed (`dirOK`, `modeOK`,
`multOK`).

The default build keeps the axiom. The optional target `MathriTMD` builds this module and checks
it against it.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.TMD
import Mathri.Pi.F32.CR.CellPoly.CertReal
import Mathri.Pi.F32.CR.CellPoly.CertTan
import Mathri.Pi.F32.CR.CellPoly.CertNearTan
import Mathri.Pi.F32.CR.TMDTanNear

@[expose] public section

namespace Mathri.Pi.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.TMD Mathri.LaneGeo Mathri.Pi.F32.CR FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## `tan(πr)`, `0 < r < 1/2` -/

/-- **`tan(πr)`, `2^-29 ≤ r < 1/4`**, through a lane of `T k`. -/
private theorem cellTan_T {r : ℝ} (hg : OnGrid r) (h1 : 1 / 2 ^ 29 ≤ r) (h2 : r < 1 / 4)
    (hnh : ∀ p ∈ CertTan.tanNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 47) (tan (π * r)) := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
  have hEl : -29 ≤ E := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-29 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 := by norm_num
    exact absurd (hE2.trans_le (this.trans e.le)) (not_lt.2 h1)
  have hEh : E ≤ -3 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (-2 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    exact absurd (lt_of_le_of_lt (this.trans hE1) h2) (by rw [e]; exact lt_irrefl _)
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, E = -(k : ℤ) := ⟨(-E).toNat, by omega⟩
  have hk1 : 3 ≤ k := by omega
  have hk2 : k ≤ 29 := by omega
  obtain ⟨hok, hK⟩ := CertTan.T_ok k hk1 hk2
  set J := M - 2 ^ 23 with hJ
  have hMJ : 2 ^ 23 + J = M := by omega
  have hrJ : r = ((2 ^ 23 + J : ℕ) : ℝ) / 2 ^ (k + 23) := by
    rw [hMJ, hM, hk, show -(k : ℤ) - 23 = -((k + 23 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, div_eq_mul_inv]
  have hv : tanV false 0 (k + 23) (2 ^ 23 + J) = tan (π * r) := by
    unfold tanV fTn; rw [hrJ]; simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, div_one]
  have hy0 : 0 < π * r := mul_pos pi_pos hr
  have hT0 : 0 < tan (π * r) := tan_pos_of_pos_of_lt_pi_div_two hy0 (by nlinarith only [h2, pi_pos])
  have hc := hok.cell (J := J) (by omega)
    (fun hJh => by
      have := List.all_eq_true.1 hok.hard J hJh
      simp only [memR, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨p, hp, hpe⟩ := this
      apply hnh p hp
      rw [hrJ, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hpe)
    (b := 1 / 2 ^ 47 * tan (π * r)) (by positivity) (by rw [hv, hK]; norm_num)
  rw [hv] at hc
  unfold CellV; rw [abs_of_pos hT0]; exact hc

/-- `tan(πr)` near the pole, `r = 1/2 - m·2^-25` (`Mathri.Pi.F32.CR.pole_bounds`). -/
private theorem pole_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 23) :
    1 ≤ tan (π * (((2 ^ 24 - m : ℕ) : ℝ) / 2 ^ 25)) := by
  have hm : ((2 ^ 24 - m : ℕ) : ℝ) = 2 ^ 24 - m := by rw [Nat.cast_sub (by omega)]; norm_num
  set y := π * (m / 2 ^ 25)
  have hry : π * (((2 ^ 24 - m : ℕ) : ℝ) / 2 ^ 25) = π / 2 - y := by simp only [y, hm]; ring
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2' : (m : ℝ) < 2 ^ 23 := by exact_mod_cast hm2
  have hy0 : 0 < y := by positivity
  have hy1 : y < π / 4 := by
    simp only [y]
    rw [lt_div_iff₀ (by norm_num), mul_assoc, mul_lt_iff_lt_one_right pi_pos, div_mul_eq_mul_div,
      div_lt_one (by norm_num)]
    linarith only [hm2']
  have hsp : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith only [hy1, pi_pos])
  rw [hry, tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  have hcy : sin y ≤ cos y := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hy0.le (by linarith only [pi_pos, hy0]) (by linarith only [hy1])
  rw [le_div_iff₀ hsp]; linarith only [hcy]

/-- **`tan(πr)`, `1/4 < r < 1/2`**, through a lane of `P k` or a cell. -/
private theorem cellTan_P {r : ℝ} (hg : OnGrid r) (h1 : 1 / 4 < r) (h2 : r < 1 / 2)
    (hnh : ∀ p ∈ CertTan.tanNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 47) (tan (π * r)) := by
  obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 25 (by norm_num; linarith only [h1])
    (by norm_num; linarith only [h2])
  have hM1' : 2 ^ 23 < M := by
    by_contra hc
    have : M = 2 ^ 23 := by omega
    rw [hM, this] at h1; norm_num at h1
  set m := 2 ^ 24 - M with hm
  have hMm : 2 ^ 24 - m = M := by omega
  have hrm : r = ((2 ^ 24 - m : ℕ) : ℝ) / 2 ^ 25 := by rw [hMm, hM]
  have hT1 := pole_bounds (m := m) (by omega) (by omega)
  rw [← hrm] at hT1
  set T := tan (π * r)
  -- the lane: `tan(πr)/2^e0`
  have scaled : ∀ {R : RegionTn} {n0 cnt e0 : ℕ} {hh : ℕ → Bool},
      TnCellOK R 25 n0 cnt e0 150 false hh ∧ R.C.K = 8192 →
      (∀ J, hh J = true → ((n0 + J : ℕ) : ℝ) / 2 ^ 25 ≠ r) →
      e0 ≤ 30 → ∀ J < cnt, n0 + J = M → CellV (1 / 2 ^ 47) T := by
    intro R n0 cnt e0 hh h hhr he J hJ hnJ
    have hrJ : r = ((n0 + J : ℕ) : ℝ) / 2 ^ 25 := by rw [hnJ, hM]
    have hv : tanV false e0 25 (n0 + J) = T / 2 ^ e0 := by
      unfold tanV fTn; rw [← hrJ]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    have hp : (0 : ℝ) < 2 ^ e0 := by positivity
    have hc := h.1.cell (J := J) hJ
      (fun hJh => hhr J (List.all_eq_true.1 h.1.hard J hJh) hrJ.symm)
      (b := 1 / 2 ^ 47 * T / 2 ^ e0) (by positivity) (by rw [hv, h.2]; exact le_of_eq (by push_cast; ring))
    rw [hv] at hc
    have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
    have he' : (2 : ℝ) ^ e0 ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) he
    have e126 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
    have hs := cellAt_scale hc (by positivity)
      (by
        rw [e126, ← sub_div, le_div_iff₀ hp]
        have : 1 / 2 ^ 126 * 2 ^ e0 ≤ (1 : ℝ) / 2 ^ 96 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [he']
        nlinarith only [this, hT1])
      (e0 : ℤ)
      (by
        rw [e126, zpow_natCast, mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
        nlinarith only [hT1])
    rw [zpow_natCast, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne'] at hs
    unfold CellV; rw [abs_of_pos hT0]; exact hs
  have hhr : ∀ n0 : ℕ, ∀ J, memR CertTan.tanNearR (n0 + J) 25 = true →
      ((n0 + J : ℕ) : ℝ) / 2 ^ 25 ≠ r := by
    intro n0 J hm' he
    simp only [memR, List.any_eq_true, beq_iff_eq] at hm'
    obtain ⟨p, hp, hpe⟩ := hm'
    apply hnh p hp
    rw [← he, div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hpe
  rcases lt_or_ge m 64 with hm64 | hm64
  · exact scaled (CertTan.C_ok m (by omega) (by omega)) (fun J h => hhr _ J h)
      ((CertTan.eC_le m).trans (by norm_num)) 0 (by norm_num) (by omega)
  · set j := Nat.log 2 m with hj
    have hj1 : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hj2 : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hj6 : 6 ≤ j := by
      by_contra hc; push Not at hc
      have : 2 ^ (j + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hj22 : j ≤ 22 := by
      by_contra hc; push Not at hc
      have : 2 ^ 23 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hc
      omega
    have h := CertTan.P_ok (25 - j) (by omega) (by omega)
    rw [show 26 - (25 - j) = j + 1 by omega, show 25 - (25 - j) = j by omega] at h
    have hp : 2 ^ (j + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact scaled h (fun J h => hhr _ J h) (by omega) (2 ^ (j + 1) - 1 - m)
      (by rw [pow_succ] at hj2 ⊢; omega) (by omega)

/-- `y ≤ tan y ≤ y + δ·y` for `0 < y ≤ c ≤ 1/2`, `c² ≤ δ`. -/
private theorem tan_lin {y c δ : ℝ} (hy0 : 0 < y) (hy : y ≤ c) (hc : c ≤ 1 / 2) (hδ : c ^ 2 ≤ δ) :
    y ≤ tan y ∧ tan y ≤ y + δ * y := by
  obtain ⟨t1, t2⟩ := tan_cube hy0 (hy.trans hc)
  have h2 : y ^ 2 ≤ δ := (pow_le_pow_left₀ hy0.le hy 2).trans hδ
  have : y ^ 3 ≤ δ * y := by
    rw [show y ^ 3 = y ^ 2 * y by ring]; exact mul_le_mul_of_nonneg_right h2 hy0.le
  exact ⟨t1, by linarith only [t2, this]⟩

/-- **`tan(πr)`, `2^-126 ≤ r < 2^-29`**: `πr` through `L`, scaled. -/
private theorem cellTan_L {r : ℝ} (hg : OnGrid r) (h1 : 1 / 2 ^ 126 ≤ r) (h2 : r < 1 / 2 ^ 29)
    (hnh : ∀ p ∈ CertTan.tanNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 47) (tan (π * r)) := by
  have hpi := pi_lt_d4
  have hpi3 := pi_gt_three
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
  have hEh : E ≤ -30 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (-29 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 := by norm_num
    exact absurd (lt_of_le_of_lt (this.trans hE1) h2) (by rw [e]; exact lt_irrefl _)
  have hEl : -126 ≤ E := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
    exact absurd (hE2.trans_le (this.trans e.le)) (not_lt.2 h1)
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, E = 23 - (k : ℤ) := ⟨(23 - E).toNat, by omega⟩
  have hk1 : 53 ≤ k := by omega
  have hk2 : k ≤ 149 := by omega
  obtain ⟨hok, hK⟩ := CertTan.L_ok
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
    (b := 8240 / 2 ^ 60 * tanV true 0 49 (2 ^ 23 + J)) (by rw [hv]; positivity)
    (by rw [hK]; norm_num)
  rw [hv] at hc
  have hτX : 2 ^ (E + 26) * X = π * r := by
    rw [hX, hrM]
    have : (2 : ℝ) ^ (E + 26) = 2 ^ 49 / 2 ^ k := by
      rw [hk, show (23 : ℤ) - k + 26 = 49 - k by ring, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
    rw [this]; field_simp
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
  have hs := cellAt_scale hc (by positivity)
    (by rw [e126]; nlinarith only [hX1]) (E + 26)
    (by
      rw [mul_sub, hτX, show 2 ^ (E + 26) * (8240 / 2 ^ 60 * X) = 8240 / 2 ^ 60 * (π * r) by
        rw [← hτX]; ring, e126]
      nlinarith only [h1, hpi3, hr])
  rw [hτX, show 2 ^ (E + 26) * (8240 / 2 ^ 60 * X) = 8240 / 2 ^ 60 * (π * r) by rw [← hτX]; ring] at hs
  have hy0 : 0 < π * r := mul_pos pi_pos hr
  have hyc : π * r ≤ 3.1416 / 2 ^ 29 := by
    have := mul_le_mul_of_nonneg_left h2.le pi_pos.le
    have e : π * (1 / 2 ^ 29) ≤ 3.1416 / 2 ^ 29 := by rw [mul_one_div]; gcongr
    linarith only [this, e]
  obtain ⟨t1, t2⟩ := tan_lin hy0 hyc (by norm_num) (δ := 40 / 2 ^ 60) (by norm_num)
  have hT0 : 0 < tan (π * r) := lt_of_lt_of_le hy0 t1
  unfold CellV; rw [abs_of_pos hT0]
  refine cellAt_mono hs ?_ ?_
  · nlinarith only [t1, hy0]
  · have := mul_le_mul_of_nonneg_left t2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 47)
    nlinarith only [t2, this, hy0]

/-- **`tan(πr)`, `0 < r < 2^-126`**: `πr = π·m·2^-149` through `D j`. -/
private theorem cellTan_D {r : ℝ} (hg : OnGrid r) (h0 : 0 < r) (h1 : r < 1 / 2 ^ 126)
    (hnh : ∀ p ∈ CertTan.tanNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 47) (tan (π * r)) := by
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
  have hm23 : m < 2 ^ 23 := by
    have hmr : (m : ℝ) = r * 2 ^ 149 := by rw [hm]; field_simp
    have : (m : ℝ) < 2 ^ 23 := by
      have h := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 ^ 149)
      rw [hmr]; norm_num at h ⊢; linarith only [h]
    exact_mod_cast this
  set j := Nat.log 2 m with hj
  have hj1 : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hj2 : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hj22 : j ≤ 22 := by
    by_contra hc; push Not at hc
    have : 2 ^ 23 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hc
    omega
  obtain ⟨hok, hK⟩ := CertTan.D_ok j (by omega) hj22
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
    (b := 8193 / 2 ^ 60 * tanV true (123 - j) (26 + j) (2 ^ j + J)) (by rw [hv]; positivity)
    (by rw [hK]; norm_num)
  rw [hv] at hc
  have hy0 : 0 < π * r := mul_pos pi_pos h0
  have hyc : π * r ≤ 3.1416 / 2 ^ 126 := by
    have := mul_le_mul_of_nonneg_left h1.le pi_pos.le
    have e : π * (1 / 2 ^ 126) ≤ 3.1416 / 2 ^ 126 := by rw [mul_one_div]; gcongr
    linarith only [this, e]
  obtain ⟨t1, t2⟩ := tan_lin hy0 hyc (by norm_num) (δ := 1 / 2 ^ 240) (by norm_num)
  have hT0 : 0 < tan (π * r) := lt_of_lt_of_le hy0 t1
  unfold CellV; rw [abs_of_pos hT0]
  refine cellAt_mono hc ?_ ?_
  · nlinarith only [t1, hy0]
  · have := mul_le_mul_of_nonneg_left t2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 47)
    nlinarith only [t2, this, hy0]

/-- **`tan(πr)`, `0 < r < 1/2`, `r ≠ 1/4`.** -/
private theorem cellTan {r : ℝ} (hg : OnGrid r) (h0 : 0 < r) (h2 : r < 1 / 2) (h4 : r ≠ 1 / 4)
    (hnh : ∀ p ∈ CertTan.tanNearR, r ≠ p.1 / 2 ^ p.2) : CellV (1 / 2 ^ 47) (tan (π * r)) := by
  rcases lt_or_ge r (1 / 2 ^ 126) with h1 | h1
  · exact cellTan_D hg h0 h1 hnh
  rcases lt_or_ge r (1 / 2 ^ 29) with h3 | h3
  · exact cellTan_L hg h1 h3 hnh
  rcases lt_or_gt_of_ne h4 with h5 | h5
  · exact cellTan_T hg h3 h5 hnh
  · exact cellTan_P hg h5 h2 hnh

/-! ## Inputs -/

set_option maxRecDepth 4000 in
/-- **`tanpi`**, every input that is not listed. -/
private theorem tanpi_cell (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x)
    (hq : ∀ k : ℤ, (4 : ℕ) * val x ≠ k)
    (hl : tanpifCellNear.lookup (ExecFloat.Binary.toNatBits x) = none) :
    CellV (1 / 2 ^ 47) (tan (π * val x)) := by
  have hg := onGrid_val hx
  have hnS : ¬ (tanpifCellNear.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
    rw [hl]; simp
  rcases lt_or_ge (val x) (1 / 2) with h1 | h1
  · exact cellTan hg h0 h1 (fun h => hq 1 (by rw [h]; norm_num))
      (fun p hp he => hnS (dir_hit CertTan.dir_ok x hx h0 hp he))
  rcases lt_or_ge (val x) 1 with h2 | h2
  · -- `r = 1 - a`
    obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 24 (by norm_num; linarith only [h1])
      (by norm_num; linarith only [h2])
    have hM1' : 2 ^ 23 < M := by
      by_contra hc
      have : M = 2 ^ 23 := by omega
      exact hq 2 (by rw [hM, this]; norm_num)
    have c : ((2 ^ 24 - M : ℕ) : ℝ) = 2 ^ 24 - M := by rw [Nat.cast_sub hM2.le]; norm_num
    have hr : ((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24 = 1 - val x := by rw [c, hM]; field_simp
    have hMr : (2 : ℝ) ^ 23 < M := by exact_mod_cast hM1'
    rw [show π * val x = π - π * (((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24) by rw [hr]; ring, tan_pi_sub]
    refine CellV.neg (cellTan (onGrid_frac (by omega) (by norm_num)) (by rw [hr]; linarith only [h2])
      (by
        have e : (1 : ℝ) / 2 * 2 ^ 24 = 2 ^ 23 := by norm_num
        have hvx : 1 / 2 < val x := by
          rw [hM, lt_div_iff₀ (by positivity)]; linarith only [hMr, e]
        rw [hr]; linarith only [hvx])
      (fun h => hq 3 (by
        have : val x = 3 / 4 := by rw [hr] at h; linarith only [h]
        rw [this]; norm_num)) ?_)
    intro p hp he
    refine hnS (mode_hit CertTan.mode_ok x hx h0 hM hM1 hM2 hp ?_)
    rw [← hM, ← he, hr]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · -- `a = q + t·2^-23`
    obtain ⟨m, hm⟩ := int_mult hg h2
    set t := m % 2 ^ 23 with htd
    set q := m / 2 ^ 23
    have hmq : (m : ℝ) = t + 2 ^ 23 * q := by exact_mod_cast (Nat.mod_add_div m (2 ^ 23)).symm
    have ht : t < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    have e : π * val x = π * ((t : ℝ) / 2 ^ 23) + q * π := by rw [hm, hmq]; field_simp
    have hT : tan (π * val x) = tan (π * ((t : ℝ) / 2 ^ 23)) := by
      rw [e]; exact tan_periodic.nat_mul q _
    have h21 : t % 2 ^ 21 ≠ 0 := fun h => hq (4 * q + t / 2 ^ 21 : ℕ) (by
      have hj : t = 2 ^ 21 * (t / 2 ^ 21) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
      have hj' : (t : ℝ) = 2 ^ 21 * ((t / 2 ^ 21 : ℕ) : ℝ) := by exact_mod_cast hj
      rw [hm, Int.cast_natCast, hmq, hj']; push_cast; field_simp; ring)
    have hnh : ∀ (r : ℝ), (r = (t : ℝ) / 2 ^ 23 ∨ r = 1 - (t : ℝ) / 2 ^ 23) →
        ∀ p ∈ CertTan.tanNearR, r ≠ p.1 / 2 ^ p.2 := by
      intro r hr p hp he
      refine hnS (mult_hit CertTan.mult_ok x hx hm h2 hp ?_)
      rcases hr with hr | hr
      · left; rw [← hr, he]
      · right; rw [← hr, he]
    rcases lt_or_gt_of_ne (show t ≠ 2 ^ 22 by omega) with h3 | h3
    · rw [hT]
      exact cellTan (onGrid_frac (by omega) (by norm_num))
        (by have : 0 < t := by omega
            positivity)
        (by rw [div_lt_iff₀ (by positivity)]; have : (t : ℝ) < 2 ^ 22 := by exact_mod_cast h3
            linarith only [this])
        (fun h => by
          have : (t : ℝ) = 2 ^ 21 := by field_simp at h; linarith only [h]
          have : t = 2 ^ 21 := by exact_mod_cast this
          omega)
        (hnh _ (Or.inl rfl))
    · have c : ((2 ^ 23 - t : ℕ) : ℝ) = 2 ^ 23 - t := by rw [Nat.cast_sub ht.le]; norm_num
      have e2 : π * ((t : ℝ) / 2 ^ 23) = π - π * (((2 ^ 23 - t : ℕ) : ℝ) / 2 ^ 23) := by
        rw [c]; field_simp; ring
      have e3 : ((2 ^ 23 - t : ℕ) : ℝ) / 2 ^ 23 = 1 - (t : ℝ) / 2 ^ 23 := by rw [c]; field_simp
      rw [hT, e2, tan_pi_sub]
      refine CellV.neg (cellTan (onGrid_frac (by omega) (by norm_num))
        (by have : 0 < 2 ^ 23 - t := by omega
            positivity)
        (by rw [e3]; have : (2 : ℝ) ^ 22 < t := by exact_mod_cast h3
            rw [sub_lt_comm, lt_div_iff₀ (by positivity)]; linarith only [this])
        (fun h => by
          rw [e3] at h
          have : (t : ℝ) = 3 * 2 ^ 21 := by field_simp at h; linarith only [h]
          have : t = 3 * 2 ^ 21 := by exact_mod_cast this
          omega)
        (by rw [e3]; exact hnh _ (Or.inr rfl)))

end Mathri.Pi.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.Pi.F32.CR.CellPoly _root_.Real

/-- **The statement of the axiom `tanpif_cell`, proved**, with no axiom beyond Lean's. -/
theorem tanpif_cell_proved : PifCellT (fun v => tan (π * v)) 0 (2 ^ 21) 4 tanpifCellNear := by
  intro x hx h0 _ _ hq
  split
  · rename_i n hn
    exact near_sound CertNearTan.near_ok x hn
  · rename_i hn
    have := tanpi_cell x hx h0 hq hn
    unfold CellV CellAt at this
    simpa only [pifCellBT] using this

end Mathri.TMD
