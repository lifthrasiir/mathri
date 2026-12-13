/-
The binary32 `sin(πr)`, `r ∈ (0, 1/2]`, and `cos(πa)`, `a ∈ [0, 1/4)`, decide their inputs
(`goodSin`, `goodCos`), outside the reduced hard arguments of `Mathri.Pi.F32.CR.PiCells`.

* `r ≥ 2^-26`: a lane of `S k`; `a ≥ 2^-14`: a lane of `C k`.
* `r < 2^-26`: `sin(πr)` normal, through `S 26` (`good_scaled`); within `b` of `2^-126`, both ends
  round to `2^-126`; subnormal, through `D j` (`good_sub`).
* `r = 1/2` and `a < 2^-14`: both ends round to `1`.
-/
module

public import Mathri.Pi.F32.CR.PiCert
public import Mathri.Pi.F32.CR.TMDPiLanes
public import Mathri.Pi.F32.CR.TMDPiNear

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The claim of `Mathri.TMD.PifTMD` for an input `A` without a listed result. -/
def GoodP (fn : PiFn) (A : ℝ) : Prop :=
  Model.roundAt fmt (pifR fn A - pifB fn A) = Model.roundAt fmt (pifR fn A + pifB fn A)

/-- `r` in a binade `[2^E, 2^(E+1))`: `r = M·2^(E-23)`, `2^23 ≤ M < 2^24`. -/
theorem mant_of {r : ℝ} (hg : OnGrid r) {E : ℤ} (h1 : (2 : ℝ) ^ E ≤ r) (h2 : r < 2 ^ (E + 1)) :
    ∃ M : ℕ, r = M * 2 ^ (E - 23) ∧ 2 ^ 23 ≤ M ∧ M < 2 ^ 24 := by
  have hr : 0 < r := lt_of_lt_of_le (zpow_pos (by norm_num) _) h1
  obtain ⟨n, hn⟩ := exists_int_of_le hg E (by rwa [abs_of_pos hr])
  have hp : (0 : ℝ) < 2 ^ (E - 23) := zpow_pos (by norm_num) _
  have eE : (2 : ℝ) ^ E = 2 ^ 23 * 2 ^ (E - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have eE1 : (2 : ℝ) ^ (E + 1) = 2 ^ 24 * 2 ^ (E - 23) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rw [hn, eE] at h1
  rw [hn, eE1] at h2
  have a1 : (2 : ℝ) ^ 23 ≤ n := le_of_mul_le_mul_right h1 hp
  have a2 : (n : ℝ) < 2 ^ 24 := lt_of_mul_lt_mul_right h2 hp.le
  have b1 : (2 : ℤ) ^ 23 ≤ n := by exact_mod_cast a1
  have b2 : n < (2 : ℤ) ^ 24 := by exact_mod_cast a2
  refine ⟨n.toNat, ?_, by omega, by omega⟩
  rw [hn]; congr 1
  have : ((n.toNat : ℤ) : ℝ) = n := by rw [Int.toNat_of_nonneg (by omega)]
  rw [← this]; rfl

private theorem sin_ge (r : ℝ) (h0 : 0 ≤ r) (h2 : r ≤ 1 / 2) : 2 * r ≤ sin (π * r) := by
  have := mul_le_sin (x := π * r) (by positivity) (by nlinarith only [h2, pi_pos])
  have e : 2 / π * (π * r) = 2 * r := by field_simp
  linarith only [this, e]

/-- `b ≤ K·2^-60·V` and `b ≤ V/2^30`, for `V ≥ 2^-60` and `K ≥ 1601`. -/
private theorem b_le {V : ℝ} (hV : 1 / 2 ^ 60 ≤ V) {K : ℕ} (hK : 1601 ≤ K) :
    25 / 2 ^ 54 * |V| + 1 / 2 ^ 190 ≤ K / 2 ^ 60 * V ∧
      25 / 2 ^ 54 * |V| + 1 / 2 ^ 190 ≤ V / 2 ^ 30 := by
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  rw [abs_of_nonneg hV0]
  have hKr : (1601 : ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · have : 1601 / 2 ^ 60 * V ≤ K / 2 ^ 60 * V := by gcongr
    nlinarith only [this, hV]
  · nlinarith only [hV]

/-- **`sin(πr)`, `2^-26 ≤ r < 1/2`**, through a lane of `S k`. -/
private theorem goodSin_lane {r : ℝ} (hg : OnGrid r) (h1 : 1 / 2 ^ 26 ≤ r) (h2 : r < 1 / 2)
    (hnh : ∀ p ∈ PiCells.sinHardR, r ≠ p.1 / 2 ^ p.2) : GoodP .sin r := by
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
  obtain ⟨hok, hnb, hlen, hK, hhard⟩ := PiCert.S_ok k hk1 hk2
  set J := M - 2 ^ 23 with hJ
  have hrJ : r = (2 ^ 23 + J : ℕ) / 2 ^ (k + 23) := by
    rw [hM, show 2 ^ 23 + J = M by omega, hk, show -(k : ℤ) - 23 = -((k + 23 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hφ : phi0 true (k + 23) (2 ^ 23) + J * (π / 2 ^ (k + 23)) = π * r := by
    rw [hrJ]; unfold phi0; simp only [↓reduceIte]; push_cast; ring
  have hKk : 1601 ≤ (PiCert.piS k).C.K := le_trans (by split_ifs <;> norm_num) hK
  have hV : 1 / 2 ^ 60 ≤ sin (π * r) := by
    have := sin_ge r hr.le h2.le; nlinarith only [this, h1]
  obtain ⟨b1, b2⟩ := b_le hV hKk
  have hg' := pi_good hok (J := J) (by rw [hnb, hlen]; norm_num; omega)
    (fun hJh => by
      have := List.all_eq_true.1 hhard J hJh
      unfold memR at this
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 this
      have hpe : (2 ^ 23 + J) * 2 ^ p.2 = p.1 * 2 ^ (k + 23) := by simpa using hpe
      apply hnh p hp
      rw [hrJ, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hpe)
    (by rw [hφ]; nlinarith only [h2, pi_pos]) (b := 25 / 2 ^ 54 * |sin (π * r)| + 1 / 2 ^ 190)
    (by positivity) (by rw [hφ]; exact b1) (by rw [hφ]; exact b2)
  rw [hφ] at hg'
  exact hg'

/-- **`sin(πr)`, `0 < r ≤ 1/2`.** -/
theorem goodSin {r : ℝ} (hg : OnGrid r) (h0 : 0 < r) (h2 : r ≤ 1 / 2)
    (hnh : ∀ p ∈ PiCells.sinHardR, r ≠ p.1 / 2 ^ p.2) : GoodP .sin r := by
  rcases eq_or_lt_of_le h2 with h | h
  · -- `r = 1/2`
    simp only [GoodP, pifR, pifB]
    rw [h, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, abs_one]
    rw [round_one (by rw [abs_lt]; constructor <;> norm_num),
      round_one (by rw [abs_lt]; constructor <;> norm_num)]
  rcases le_or_gt (1 / 2 ^ 26) r with h1 | h1
  · exact goodSin_lane hg h1 h hnh
  have hpb := pi_bounds
  have hV0 := sin_ge r h0.le h2
  have hVle : sin (π * r) ≤ π * r := sin_le (by positivity)
  simp only [GoodP, pifR, pifB]
  rw [abs_of_nonneg (by linarith only [hV0, h0])]
  set V := sin (π * r) with hVd
  set b := 25 / 2 ^ 54 * V + 1 / 2 ^ 190
  have hb0 : 0 ≤ b := by simp only [b]; nlinarith only [hV0, h0]
  by_cases hA : (2 : ℝ) ^ (-126 : ℤ) ≤ V - b
  · -- `sin(πr)` normal: through `S 26`
    obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
    have hEh : E ≤ -27 := by
      by_contra hc; push Not at hc
      have : (2 : ℝ) ^ (-26 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
      exact absurd (lt_of_le_of_lt (this.trans hE1) h1) (by rw [e]; exact lt_irrefl _)
    have hEl : -128 ≤ E := by
      by_contra hc; push Not at hc
      have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-128 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-128 : ℤ) = 1 / 2 ^ 128 := by norm_num
      have e2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
      have hpr : π * r ≤ 3.15 * r := mul_le_mul_of_nonneg_right hpb.2.le h0.le
      rw [e] at this; rw [e2] at hA
      linarith only [this, hE2, hA, hb0, hVle, hpr]
    obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
    obtain ⟨hok, hnb, hlen, hK, -⟩ := PiCert.S_ok 26 (by norm_num) le_rfl
    set J := M - 2 ^ 23 with hJ
    set x := π * ((2 ^ 23 + J : ℕ) / 2 ^ 49) with hx
    have hφ : phi0 true (26 + 23) (2 ^ 23) + J * (π / 2 ^ (26 + 23)) = x := by
      unfold phi0; simp only [↓reduceIte, hx]; push_cast; ring
    have hMJ : 2 ^ 23 + J = M := by omega
    have hx1 : π / 2 ^ 26 ≤ x := by
      rw [hx, hMJ]
      have : ((2 : ℝ) ^ 23) ≤ M := by exact_mod_cast hM1
      rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith only [this, pi_pos]
    have hx2 : x ≤ π / 2 ^ 25 := by
      rw [hx, hMJ]
      have : (M : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hM2.le
      rw [le_div_iff₀ (by positivity)]; field_simp; nlinarith only [this, pi_pos]
    have hW0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi (le_trans (by positivity) hx1)
      (by nlinarith only [hx2, pi_pos])
    have hW := pi_good hok (J := J) (by rw [hnb, hlen]; norm_num; omega)
      (by rw [PiCert.S26_hard]; simp) (by rw [hφ]; nlinarith only [hx2, pi_pos])
      (b := 3400 / 2 ^ 60 * sin x) (by positivity)
      (by rw [hφ]; simp only [↓reduceIte] at hK
          exact mul_le_mul_of_nonneg_right (by gcongr; exact_mod_cast hK) hW0)
      (by rw [hφ]; nlinarith only [hW0])
    rw [hφ] at hW
    have hτx : 2 ^ (E + 26) * x = π * r := by
      rw [hx, hMJ, hM]
      have : (2 : ℝ) ^ (E - 23) = 2 ^ (E + 26) / 2 ^ 49 := by
        rw [eq_div_iff (by positivity), show (2 : ℝ) ^ 49 = 2 ^ (49 : ℤ) by norm_cast,
          ← zpow_add₀ (by norm_num), show E - 23 + 49 = E + 26 by ring]
      rw [this]; ring
    have := good_scaled (τ := 2 ^ (E + 26)) (k := E + 26) rfl (by omega) (by omega) hx1 hx2 hW
      (by rw [hτx]; exact hA)
    rw [hτx] at this
    exact this
  by_cases hB : (2 : ℝ) ^ (-126 : ℤ) ≤ V
  · -- within `b` of `2^-126`
    push Not at hA
    have e2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
    have hbd : b = 25 / 2 ^ 54 * V + 1 / 2 ^ 190 := rfl
    rw [e2] at hA hB
    have hb : b < 1 / 2 ^ 151 := by linarith only [hA, hbd]
    rw [round_tiny (by rw [e2, abs_lt]; constructor <;> linarith only [hA, hB, hb, hb0]),
      round_tiny (by rw [e2, abs_lt]; constructor <;> linarith only [hA, hB, hb, hb0])]
  · -- `sin(πr)` subnormal: through `D j`
    push Not at hB
    have e2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
    obtain ⟨m0, e0, hr, hm0, he0⟩ := hg
    -- `m = r·2^149`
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
    have hm22 : m < 2 ^ 22 := by
      rw [e2] at hB
      have hr127 : r < 1 / 2 ^ 127 := by linarith only [hV0, hB]
      have hmr : (m : ℝ) = r * 2 ^ 149 := by rw [hm]; field_simp
      have : (m : ℝ) < 2 ^ 22 := by
        have h := mul_lt_mul_of_pos_right hr127 (by positivity : (0 : ℝ) < 2 ^ 149)
        rw [hmr]; norm_num at h ⊢; linarith only [h]
      exact_mod_cast this
    set j := Nat.log 2 m with hj
    have hj1 : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hj2 : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hj21 : j ≤ 21 := by
      by_contra hc; push Not at hc
      have : 2 ^ 22 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hc
      omega
    obtain ⟨hok, hcnt, hK, hhard⟩ := PiCert.D_ok j hj21
    set J := m - 2 ^ j with hJ
    have hmJ : 2 ^ j + J = m := by omega
    set x := phi0 true (26 + j) (2 ^ j) + J * (π / 2 ^ (26 + j)) with hx
    have hxe : x = π * (m / 2 ^ (26 + j)) := by
      rw [hx, ← hmJ]; unfold phi0; simp only [↓reduceIte]; push_cast; ring
    have hx1 : π / 2 ^ 26 ≤ x := by
      rw [hxe]
      have : ((2 : ℝ) ^ j) ≤ m := by exact_mod_cast hj1
      rw [div_le_iff₀ (by positivity), pow_add]; field_simp; nlinarith only [this, pi_pos]
    have hx2 : x ≤ π / 2 ^ 25 := by
      rw [hxe]
      have : (m : ℝ) ≤ 2 ^ j * 2 := by rw [← pow_succ]; exact_mod_cast hj2.le
      have hq : (m : ℝ) / 2 ^ (26 + j) ≤ 1 / 2 ^ 25 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]; linarith only [this]
      have := mul_le_mul_of_nonneg_left hq pi_pos.le
      rw [mul_one_div] at this; exact this
    have hfar : ∀ (n : ℕ) (e : ℤ), -149 ≤ e → n < 2 ^ 24 →
        |(n : ℝ) * 2 ^ e - sin x| ≤ (PiCert.piD j).C.K / 2 ^ 60 * sin x → False :=
      fun n e he hn hd => pi_far hok (J := J) (by rw [hcnt]; omega) (by rw [hhard]; simp)
        (by rw [← hx]; nlinarith only [hx2, pi_pos]) le_rfl he hn hd
    have hτx : 2 ^ ((j : ℤ) - 123) * x = π * r := by
      rw [hxe, hm, zpow_sub₀ (by norm_num), zpow_natCast]
      field_simp; ring
    have := good_sub (τ := 2 ^ ((j : ℤ) - 123)) hj21 rfl hx1 hx2 hK hfar
      (by rw [hτx]; exact hB)
      (by rw [hτx]
          have : (2 : ℝ) / 2 ^ 149 ≤ 2 * r := by
            rw [hm]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            rw [mul_div_assoc']; gcongr; linarith only [this]
          norm_num at this ⊢; linarith only [this, hV0])
    rw [hτx] at this
    exact this

/-- **`cos(πa)`, `0 ≤ a < 1/4`.** -/
theorem goodCos {a : ℝ} (hg : OnGrid a) (h0 : 0 ≤ a) (h2 : a < 1 / 4)
    (hnh : ∀ p ∈ PiCells.cosHardA, a ≠ p.1 / 2 ^ p.2) : GoodP .cos a := by
  have hpb := pi_bounds
  have hc1 := one_sub_sq_div_two_le_cos (x := π * a)
  have hc2 := cos_le_one (π * a)
  rcases lt_or_ge a (1 / 2 ^ 14) with h1 | h1
  · -- `a < 2^-14`: both ends round to `1`
    simp only [GoodP, pifR, pifB]
    have hsq : (π * a) ^ 2 / 2 < 0.65 / 2 ^ 25 := by
      have : π * a < 3.15 / 2 ^ 14 := by nlinarith only [h1, hpb.2, h0, pi_pos]
      have h := pow_lt_pow_left₀ this (by positivity) (two_ne_zero)
      have e : ((3.15 : ℝ) / 2 ^ 14) ^ 2 / 2 < 0.65 / 2 ^ 25 := by norm_num
      linarith only [h, e]
    have hcp : 0 ≤ cos (π * a) := by nlinarith only [hc1, hsq]
    rw [abs_of_nonneg hcp]
    rw [round_one (by rw [abs_lt]; constructor <;> nlinarith only [hc1, hc2, hsq, hcp]),
      round_one (by rw [abs_lt]; constructor <;> nlinarith only [hc1, hc2, hsq, hcp])]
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
  obtain ⟨hok, hnb, hlen, hK, hhard⟩ := PiCert.C_ok k hk1 hk2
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
    have : π * a ≤ 3.15 / 4 := by nlinarith only [h2, hpb.2, h0, pi_pos]
    nlinarith only [hc1, this, mul_nonneg pi_pos.le h0]
  obtain ⟨b1, b2⟩ := b_le (V := cos (π * a)) (by linarith only [hcl]) hK
  have hg' := pi_good hok (J := J) (by rw [hnb, hlen]; norm_num; omega)
    (fun hJh => by
      have := List.all_eq_true.1 hhard J hJh
      unfold memR at this
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 this
      have hpe : (2 ^ 24 - 1 - J) * 2 ^ p.2 = p.1 * 2 ^ (k + 23) := by simpa using hpe
      rw [hMJ] at hpe
      apply hnh p hp
      rw [haM, div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast hpe)
    (by rw [hφ]; nlinarith only [h0, pi_pos]) (b := 25 / 2 ^ 54 * |cos (π * a)| + 1 / 2 ^ 190)
    (by positivity) (by rw [hφ, sin_pi_div_two_sub]; exact b1)
    (by rw [hφ, sin_pi_div_two_sub]; exact b2)
  rw [hφ, sin_pi_div_two_sub] at hg'
  exact hg'

end Mathri.Pi.F32.CR
