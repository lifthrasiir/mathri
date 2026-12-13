/-
The binary32 `tan(πr)`, `0 < r < 2^-26`, decides its input (`goodTan_small`): normal through the
lanes of `L` (`tgood_scaled`), within `b` of `2^-126` rounding to `2^-126` at both ends, and
subnormal through `D j` (`tgood_sub`).
-/
module

public import Mathri.Pi.F32.CR.TMDTanCore

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD Mathri.LaneGeo FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- **`tan(πr)`, `0 < r < 2^-26`.** -/
theorem goodTan_small {r : ℝ} (hg : OnGrid r) (h0 : 0 < r) (h1 : r < 1 / 2 ^ 26) :
    GoodP .tan r := by
  have hpb := pi_bounds
  have hπr : π * r ≤ 1 / 2 ^ 20 := by
    have : π * r ≤ 3.15 * (1 / 2 ^ 26) := mul_le_mul hpb.2.le h1.le h0.le (by norm_num)
    linarith only [this]
  have hy0 : 0 < π * r := mul_pos pi_pos h0
  obtain ⟨t1, t2⟩ := tan_cube hy0 (by linarith only [hπr])
  obtain ⟨hV0, hb⟩ := pifB_small h0 hπr
  simp only [GoodP, pifR]
  set V := tan (π * r) with hVd
  set b := pifB .tan r
  have hbd : b = 1 / 2 ^ 48 * |V| + 2 * (1 / 2 ^ 190 * (1 + |V|) / |cos (π * r)|) := rfl
  rw [← hbd] at hb
  have hb0 : 0 ≤ b := by rw [hbd]; positivity
  have hpr : π * r ≤ 3.15 * r := mul_le_mul_of_nonneg_right hpb.2.le h0.le
  have hy3 : (π * r) ^ 3 ≤ π * r := by
    have : (π * r) ^ 2 ≤ 1 := by nlinarith only [hπr, hy0]
    nlinarith only [this, hy0]
  have hVle : V ≤ 6.3 * r := by linarith only [t2, hy3, hpr]
  by_cases hA : (2 : ℝ) ^ (-126 : ℤ) ≤ V - b
  · -- `tan(πr)` normal: through `L`
    obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
    have hEh : E ≤ -27 := by
      by_contra hc; push Not at hc
      have : (2 : ℝ) ^ (-26 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
      exact absurd (lt_of_le_of_lt (this.trans hE1) h1) (by rw [e]; exact lt_irrefl _)
    have hEl : -129 ≤ E := by
      by_contra hc; push Not at hc
      have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-129 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-129 : ℤ) = 1 / 2 ^ 129 := by norm_num
      have e2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
      rw [e] at this; rw [e2] at hA
      linarith only [this, hE2, hA, hb0, hVle]
    obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg hE1 hE2
    have h := TanCert.L_ok
    set J := M - 2 ^ 23
    have hMJ : 2 ^ 23 + J = M := by omega
    set x := π * (((2 ^ 23 + J : ℕ) : ℝ) / 2 ^ 49) with hx
    have hv : tanV true 0 49 (2 ^ 23 + J) = x := by
      unfold tanV fTn; simp only [↓reduceIte, pow_zero, div_one, hx]
    have hx1 : π / 2 ^ 26 ≤ x := by
      rw [hx, hMJ]
      have : ((2 : ℝ) ^ 23) ≤ M := by exact_mod_cast hM1
      rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith only [this, pi_pos]
    have hx2 : x ≤ π / 2 ^ 25 := by
      rw [hx, hMJ]
      have : (M : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hM2.le
      rw [le_div_iff₀ (by positivity)]; field_simp; nlinarith only [this, pi_pos]
    have hx0 : 0 ≤ x := le_trans (by positivity) hx1
    have hW := h.good (J := J) (by omega) (by rw [TanCert.L_hard]; simp)
      (b := 7600 / 2 ^ 60 * x) (by positivity) (by rw [hv]; norm_num) (by rw [hv]; nlinarith only [hx0])
    rw [hv] at hW
    have hτx : 2 ^ (E + 26) * x = π * r := by
      rw [hx, hMJ, hM]
      have : (2 : ℝ) ^ (E - 23) = 2 ^ (E + 26) / 2 ^ 49 := by
        rw [eq_div_iff (by positivity), show (2 : ℝ) ^ 49 = 2 ^ (49 : ℤ) by norm_cast,
          ← zpow_add₀ (by norm_num), show E - 23 + 49 = E + 26 by ring]
      rw [this]; ring
    have := tgood_scaled (τ := 2 ^ (E + 26)) (k := E + 26) (b := b) rfl (by omega) (by omega) hx1 hx2
      hW hb0 (by rw [hτx]; linarith only [hb]) (by rw [hτx]; exact hA)
    rw [hτx] at this
    exact this
  by_cases hB : (2 : ℝ) ^ (-126 : ℤ) ≤ V
  · -- within `b` of `2^-126`
    push Not at hA
    have e2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
    rw [e2] at hA hB
    have hb' : b < 1 / 2 ^ 151 := by nlinarith only [hA, hb]
    rw [round_tiny (by rw [e2, abs_lt]; constructor <;> linarith only [hA, hB, hb', hb0]),
      round_tiny (by rw [e2, abs_lt]; constructor <;> linarith only [hA, hB, hb', hb0])]
  · -- `tan(πr)` subnormal: through `D j`
    push Not at hB
    have e2 : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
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
    have hm22 : m < 2 ^ 22 := by
      rw [e2] at hB
      have hr127 : r < 1 / 2 ^ 127 := by nlinarith only [t1, hB, h0, hpb.1]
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
    have h := TanCert.D_ok j (Nat.zero_le _) hj21
    set J := m - 2 ^ j
    have hmJ : 2 ^ j + J = m := by omega
    set x := π * (((2 ^ j + J : ℕ) : ℝ) / 2 ^ (26 + j)) with hx
    have hv : tanV true 0 (26 + j) (2 ^ j + J) = x := by
      unfold tanV fTn; simp only [↓reduceIte, pow_zero, div_one, hx]
    have hxe : x = π * (m / 2 ^ (26 + j)) := by rw [hx, hmJ]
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
        |(n : ℝ) * 2 ^ e - x| ≤ TanCert.kD j / 2 ^ 60 * x → False := by
      intro n e he hn hd
      rw [← hv] at hd
      exact h.far (J := J) (by omega) (by rw [TanCert.D_hard]; simp) he hn hd
    have hτx : 2 ^ ((j : ℤ) - 123) * x = π * r := by
      rw [hxe, hm, zpow_sub₀ (by norm_num), zpow_natCast]
      field_simp; ring
    have := tgood_sub (τ := 2 ^ ((j : ℤ) - 123)) (b := b) hj21 rfl hx1 hx2 (TanCert.kD_ok j hj21)
      hfar hb0 (by rw [hτx]; exact hb) (by rw [hτx]; exact hB)
      (by rw [hτx]
          have : (1 : ℝ) / 2 ^ 148 ≤ π * r := by
            rw [hm]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            norm_num; nlinarith only [this, hpb.1]
          linarith only [this, t1])
    rw [hτx] at this
    exact this

end Mathri.Pi.F32.CR
