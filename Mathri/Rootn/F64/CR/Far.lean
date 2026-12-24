/-
`a^(1/n)` for `n ∈ {-3, -2, -1, 2, 3, 4}` and a positive binary64 value `a` is either a 54-bit
number `G = Q·2^f` or farther than `2^-248·a^(1/n)` from every one (`rt_far54`), the shape of
`Mathri.Pow.zpow_far54`. With `a = X·2^e` (`X < 2^53`):

    n = k > 0:   G^k - a  is a multiple of 2^min(kf, e); Q^k < 2^216, so it is 0 or ≥ 2^-216·a
    n = -k < 0:  a·G^k - 1 is a multiple of 2^min(kf + e, 0); Q^k·X < 2^(54k + 53) ≤ 2^215

and `|R - G| < 2^-248·R` moves `G^k` within `(k + 1)·2^-248` of `a` (resp. `a·G^k` of `1`).
`n = -4` is not covered: `Q^4·X` reaches `2^269`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64

set_option exponentiation.threshold 2000

/-- The values of `n` where `rootn`'s accurate path is decided by Liouville's bound. -/
def RtFarN (n : ℤ) : Prop := n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 2 ∨ n = 3 ∨ n = 4

/-- A nonzero integer multiple of `2^g` has absolute value at least `2^g`. -/
private theorem two_zpow_le_abs_mul (K g : ℤ) (hK : K ≠ 0) :
    (2 : ℝ) ^ g ≤ |(K : ℝ) * 2 ^ g| := by
  have h1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
  have h2 : (0 : ℝ) < 2 ^ g := zpow_pos (by norm_num) g
  rw [abs_mul, abs_of_pos h2]
  exact le_mul_of_one_le_left h2.le h1

/-- `(1 + δ)^k` within `2^k·ε` of `1` for `|δ| ≤ ε ≤ 1`. -/
private theorem abs_one_add_pow_sub {δ ε : ℝ} (h : |δ| ≤ ε) (h1 : ε ≤ 1) :
    ∀ k : ℕ, |(1 + δ) ^ k - 1| ≤ (2 ^ k - 1) * ε
  | 0 => by simp
  | k + 1 => by
    have ih := abs_one_add_pow_sub h h1 k
    have hδ : |1 + δ| ≤ 2 := by
      have h2 := abs_add_le (1 : ℝ) δ
      rw [abs_one] at h2
      linarith only [h2, h, h1]
    have e : (1 + δ) ^ (k + 1) - 1 = ((1 + δ) ^ k - 1) * (1 + δ) + δ := by
      rw [pow_succ]; ring
    have h3 := mul_le_mul ih hδ (abs_nonneg _)
      (le_trans (abs_nonneg _) ih)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, pow_succ]
    linarith only [h3, h]

/-- The case `n = k > 0`: `N = Q^k`, `a = M·2^e`. -/
private theorem far_pos {N M b e : ℤ} (hN : |N| < 2 ^ 216) (hM0 : 0 < M) (hM : M < 2 ^ 53)
    (h : |(N : ℝ) * 2 ^ b - M * 2 ^ e| < M * 2 ^ e / 2 ^ 244) :
    (N : ℝ) * 2 ^ b = M * 2 ^ e := by
  have h2 : ∀ z : ℤ, (0 : ℝ) < 2 ^ z := fun z => zpow_pos (by norm_num) z
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hX : (0 : ℝ) < (M : ℝ) * 2 ^ e := mul_pos hM0' (h2 e)
  obtain ⟨g, hgb, hge, hg⟩ : ∃ g, g ≤ b ∧ g ≤ e ∧ (g = b ∨ g = e) := by
    rcases le_total b e with c | c
    · exact ⟨b, le_rfl, c, Or.inl rfl⟩
    · exact ⟨e, c, le_rfl, Or.inr rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, b = g + i := ⟨(b - g).toNat, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, e = g + j := ⟨(e - g).toNat, by omega⟩
  have hsplit : ∀ k : ℕ, (2 : ℝ) ^ (g + k) = 2 ^ k * 2 ^ g := fun k => by
    rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
  have hdiff : (N : ℝ) * 2 ^ b - M * 2 ^ e = ((N * 2 ^ i - M * 2 ^ j : ℤ) : ℝ) * 2 ^ g := by
    rw [hi, hj, hsplit, hsplit]; push_cast; ring
  by_cases hK : N * 2 ^ i - M * 2 ^ j = 0
  · rw [hK, Int.cast_zero, zero_mul] at hdiff
    exact sub_eq_zero.1 hdiff
  exfalso
  have hlow := two_zpow_le_abs_mul _ g hK
  rw [← hdiff] at hlow
  have hbig : (M : ℝ) * 2 ^ e / 2 ^ 244 ≤ 2 ^ g := by
    rw [div_le_iff₀ (by positivity)]
    rcases hg with hg | hg
    · have hN' : (N : ℝ) ≤ 2 ^ 216 := by exact_mod_cast (le_abs_self N).trans hN.le
      have hNb : (N : ℝ) * 2 ^ b ≤ 2 ^ 216 * 2 ^ b := mul_le_mul_of_nonneg_right hN' (h2 b).le
      have hhalf : (M : ℝ) * 2 ^ e / 2 ^ 244 ≤ (M : ℝ) * 2 ^ e / 2 :=
        div_le_div_of_nonneg_left hX.le (by norm_num)
          (le_self_pow₀ (by norm_num) (by norm_num))
      have hlo := (abs_lt.1 h).1
      have hup : (M : ℝ) * 2 ^ e ≤ 2 ^ 244 * 2 ^ b := by
        have e217 : (2 : ℝ) ^ 217 = 2 * 2 ^ 216 := by rw [pow_succ']
        have h3 : (M : ℝ) * 2 ^ e ≤ 2 ^ 217 * 2 ^ b := by
          rw [e217, mul_assoc]
          linarith only [hlo, hhalf, hNb]
        exact h3.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by norm_num)) (h2 b).le)
      rw [hg, mul_comm ((2 : ℝ) ^ b)]
      exact hup
    · have hM' : (M : ℝ) ≤ 2 ^ 244 := by
        have : M ≤ 2 ^ 244 := hM.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
        exact_mod_cast this
      rw [← hg, mul_comm ((2 : ℝ) ^ g)]
      exact mul_le_mul_of_nonneg_right hM' (h2 g).le
  exact absurd h (not_lt.2 (hbig.trans hlow))

/-- The case `n = -k < 0`: `P = M·Q^k`, so that `a·G^k = P·2^s`. -/
private theorem far_neg {P s : ℤ} (hP : |P| < 2 ^ 215)
    (h : |(P : ℝ) * 2 ^ s - 1| < 1 / 2 ^ 244) : (P : ℝ) * 2 ^ s = 1 := by
  have h2 : ∀ z : ℤ, (0 : ℝ) < 2 ^ z := fun z => zpow_pos (by norm_num) z
  have hsmall : (1 : ℝ) / 2 ^ 244 < 1 / 2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ < 2 ^ 244 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rcases le_or_gt 0 s with hs0 | hs0
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = j := ⟨s.toNat, by omega⟩
    have hcast : (P : ℝ) * 2 ^ (j : ℤ) - 1 = ((P * 2 ^ j - 1 : ℤ) : ℝ) * 2 ^ (0 : ℤ) := by
      rw [zpow_natCast, zpow_zero]; push_cast; ring
    by_cases hK : P * 2 ^ j - 1 = 0
    · rw [hK, Int.cast_zero, zero_mul] at hcast
      exact sub_eq_zero.1 hcast
    exfalso
    have hlow := two_zpow_le_abs_mul _ 0 hK
    rw [← hcast, zpow_zero] at hlow
    linarith only [hlow, h, hsmall]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = -j := ⟨(-s).toNat, by omega⟩
    have hcast : (P : ℝ) * 2 ^ (-j : ℤ) - 1 = ((P - 2 ^ j : ℤ) : ℝ) * 2 ^ (-j : ℤ) := by
      have : (2 : ℝ) ^ j * 2 ^ (-j : ℤ) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      push_cast
      rw [sub_mul, this]
    by_cases hK : P - 2 ^ j = 0
    · rw [hK, Int.cast_zero, zero_mul] at hcast
      exact sub_eq_zero.1 hcast
    exfalso
    have hlow := two_zpow_le_abs_mul _ (-j : ℤ) hK
    rw [← hcast] at hlow
    have hj : j ≤ 216 := by
      have hlo := (abs_lt.1 h).1
      have hhalf : (1 : ℝ) / 2 < (P : ℝ) * 2 ^ (-j : ℤ) := by linarith only [hlo, hsmall]
      have hP' : (P : ℝ) ≤ 2 ^ 215 := by exact_mod_cast (le_abs_self P).trans hP.le
      have h3 : (1 : ℝ) / 2 < 2 ^ 215 * 2 ^ (-j : ℤ) :=
        hhalf.trans_le (mul_le_mul_of_nonneg_right hP' (h2 _).le)
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h3
      have h4 : (2 : ℝ) ^ j < 2 ^ 216 := by
        have e216 : (2 : ℝ) ^ 216 = 2 * 2 ^ 215 := by rw [pow_succ']
        rw [e216]; linarith only [h3]
      exact ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h4).le
    have hjlow : (1 : ℝ) / 2 ^ 244 ≤ 2 ^ (-j : ℤ) := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith only [hlow, h, hjlow]

/-- **`a^(1/n)` is never within `2^-248·a^(1/n)` of a 54-bit number it is not**, for
`n ∈ {-3, -2, -1, 2, 3, 4}`. -/
theorem rt_far54 {a : ℝ} (ha : OnGrid a) (hpos : 0 < a) {n : ℤ} (hn : RtFarN n) {Q f : ℤ}
    (hQ : |Q| < 2 ^ 54)
    (h : |a ^ ((1 : ℝ) / n) - Q * 2 ^ f| < a ^ ((1 : ℝ) / n) / 2 ^ 248) :
    a ^ ((1 : ℝ) / n) = Q * 2 ^ f := by
  obtain ⟨M, e, hae, hM, -⟩ := ha
  have h2 : ∀ z : ℤ, (0 : ℝ) < 2 ^ z := fun z => zpow_pos (by norm_num) z
  have hM0 : 0 < M := by
    have hMr : (0 : ℝ) < M := pos_of_mul_pos_left (hae ▸ hpos) (h2 e).le
    exact_mod_cast hMr
  have hMlt : M < 2 ^ 53 := (le_abs_self M).trans_lt hM
  obtain ⟨k, hk1, hk4, hnk, hk3⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (n = k ∨ n = -k) ∧
      (n = -k → k ≤ 3) := by
    refine ⟨n.natAbs, ?_⟩
    unfold RtFarN at hn
    omega
  have hn0 : n ≠ 0 := by unfold RtFarN at hn; omega
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = a ^ ((1 : ℝ) / n) := ⟨_, rfl⟩
  rw [← hR] at h ⊢
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hpos _
  have hRn : R ^ n = a := by
    rw [hR, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le, one_div_mul_cancel hnr,
      Real.rpow_one]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Q * 2 ^ f := ⟨_, rfl⟩
  rw [← hG] at h ⊢
  -- `G = R(1 + δ)`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (G - R) / R := ⟨_, rfl⟩
  have hGR : G = R * (1 + δ) := by rw [hδ]; field_simp; ring
  have hδ1 : |δ| ≤ 1 / 2 ^ 248 := by
    have h1 : |G - R| < R / 2 ^ 248 := by rwa [abs_sub_comm]
    rw [hδ, abs_div, abs_of_pos hR0, div_le_iff₀ hR0, one_div_mul_eq_div]
    exact h1.le
  have hpw : |(1 + δ) ^ k - 1| < 1 / 2 ^ 244 := by
    have h1 := abs_one_add_pow_sub hδ1 (by norm_num) k
    have h3 : (2 : ℝ) ^ k - 1 ≤ 15 := by
      have h4 : (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk4
      have h5 : (2 : ℝ) ^ 4 = 16 := by norm_num
      linarith only [h4, h5]
    have h5 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 / 2 ^ 248 by positivity)
    have h6 : (15 : ℝ) * (1 / 2 ^ 248) < 1 / 2 ^ 244 := by norm_num
    linarith only [h1, h5, h6]
  have hGpos : 0 < G := by
    have h1 : (1 : ℝ) / 2 ^ 248 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) (by norm_num)
    have h3 := (abs_le.1 hδ1).1
    rw [hGR]; exact mul_pos hR0 (by linarith only [h1, h3])
  have hQk : |Q ^ k| < 2 ^ (54 * k) := by
    rw [abs_pow, pow_mul]; exact pow_lt_pow_left₀ hQ (abs_nonneg _) (by omega)
  have hGk : G ^ k = ((Q ^ k : ℤ) : ℝ) * 2 ^ (f * k) := by
    rw [hG, mul_pow, zpow_mul, zpow_natCast]; push_cast; ring
  -- it suffices that `G^n = a`
  suffices hGn : G ^ n = a by
    have h1 : G ^ k = R ^ k := by
      rcases hnk with hk | hk
      · rw [hk, zpow_natCast] at hGn hRn; rw [hGn, hRn]
      · rw [hk, zpow_neg, zpow_natCast] at hGn hRn
        exact inv_injective (hGn.trans hRn.symm)
    exact ((pow_left_inj₀ hGpos.le hR0.le (by omega : k ≠ 0)).1 h1).symm
  rcases hnk with hk | hk
  · rw [hk, zpow_natCast] at hRn
    rw [hk, zpow_natCast]
    have hN : |Q ^ k| < 2 ^ 216 := hQk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have h1 : |G ^ k - a| < a / 2 ^ 244 := by
      have e1 : G ^ k - a = a * ((1 + δ) ^ k - 1) := by
        rw [hGR, mul_pow, hRn]; ring
      rw [e1, abs_mul, abs_of_pos hpos]
      have h3 := mul_lt_mul_of_pos_left hpw hpos
      rwa [mul_one_div] at h3
    rw [hGk, hae] at h1
    rw [hGk, hae]
    exact far_pos hN hM0 hMlt h1
  · have hk' := hk3 hk
    rw [hk, zpow_neg, zpow_natCast] at hRn
    rw [hk, zpow_neg, zpow_natCast]
    have hRk : a * R ^ k = 1 := by
      rw [← hRn, inv_mul_cancel₀ (pow_pos hR0 k).ne']
    have e1 : a * G ^ k = (1 + δ) ^ k := by
      rw [hGR, mul_pow, ← mul_assoc, hRk, one_mul]
    have e2 : a * G ^ k = ((M * Q ^ k : ℤ) : ℝ) * 2 ^ (e + f * k) := by
      rw [hGk, hae, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Int.cast_mul]; ring
    have hP : |M * Q ^ k| < 2 ^ 215 := by
      rw [abs_mul, abs_of_pos hM0]
      calc M * |Q ^ k| < 2 ^ 53 * 2 ^ (54 * k) :=
            mul_lt_mul'' hMlt hQk hM0.le (abs_nonneg _)
        _ ≤ 2 ^ 53 * 2 ^ (54 * 3) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        _ = 2 ^ 215 := by rw [← pow_add]
    have h1 : a * G ^ k = 1 := by
      rw [e2]; refine far_neg hP ?_
      rw [← e2, e1]; exact hpw
    exact inv_eq_of_mul_eq_one_left h1

end Mathri.Rootn
