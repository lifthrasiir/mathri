/-
`x^n` for an integer `-3 ≤ n ≤ 4` and a positive binary64 value `x` is either a 54-bit number
`Q·2^f` or farther than `2^-248·x^n` from every one. With `x = M·2^e`, `x^n - Q·2^f` (for
`n ≥ 0`), or `1 - Q·2^f·x^k` (for `n = -k`), is an integer multiple of a power of two which is
too large to fit in that window unless the integer is zero.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Pow

open Mathri.F64

/-- A nonzero integer multiple of `2^g` has absolute value at least `2^g`. -/
private theorem two_zpow_le_abs_mul (K g : ℤ) (hK : K ≠ 0) :
    (2 : ℝ) ^ g ≤ |(K : ℝ) * 2 ^ g| := by
  have h1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
  have h2 : (0 : ℝ) < 2 ^ g := zpow_pos (by norm_num) g
  rw [abs_mul, abs_of_pos h2]
  exact le_mul_of_one_le_left h2.le h1

/-- The case `n ≥ 0`, with `x^n` written as `N·2^a`. -/
private theorem far_nonneg {N Q a f : ℤ} (hN0 : 0 < N) (hN : N < 2 ^ 212) (hQ : |Q| < 2 ^ 54)
    (h : |(N : ℝ) * 2 ^ a - Q * 2 ^ f| < (N : ℝ) * 2 ^ a / 2 ^ 248) :
    (N : ℝ) * 2 ^ a = Q * 2 ^ f := by
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h2 : ∀ z : ℤ, (0 : ℝ) < 2 ^ z := fun z => zpow_pos (by norm_num) z
  have hX : (0 : ℝ) < (N : ℝ) * 2 ^ a := mul_pos hN0' (h2 a)
  -- `g = min a f`
  obtain ⟨g, hga, hgf, hg⟩ : ∃ g, g ≤ a ∧ g ≤ f ∧ (g = a ∨ g = f) := by
    rcases le_total a f with c | c
    · exact ⟨a, le_rfl, c, Or.inl rfl⟩
    · exact ⟨f, c, le_rfl, Or.inr rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a = g + i := ⟨(a - g).toNat, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, f = g + j := ⟨(f - g).toNat, by omega⟩
  have hsplit : ∀ k : ℕ, (2 : ℝ) ^ (g + k) = 2 ^ k * 2 ^ g := fun k => by
    rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
  have hdiff : (N : ℝ) * 2 ^ a - Q * 2 ^ f = ((N * 2 ^ i - Q * 2 ^ j : ℤ) : ℝ) * 2 ^ g := by
    rw [hi, hj, hsplit, hsplit]; push_cast; ring
  by_cases hK : N * 2 ^ i - Q * 2 ^ j = 0
  · rw [hK] at hdiff
    rw [Int.cast_zero, zero_mul] at hdiff
    exact sub_eq_zero.1 hdiff
  exfalso
  have hlow := two_zpow_le_abs_mul _ g hK
  rw [← hdiff] at hlow
  have hbig : (N : ℝ) * 2 ^ a / 2 ^ 248 ≤ 2 ^ g := by
    rw [div_le_iff₀ (by positivity)]
    rcases hg with hg | hg
    · have hN' : (N : ℝ) ≤ 2 ^ 248 := by
        have : N ≤ 2 ^ 248 := hN.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
        exact_mod_cast this
      rw [← hg, mul_comm ((2 : ℝ) ^ g)]
      exact mul_le_mul_of_nonneg_right hN' (h2 g).le
    · have hQ' : (Q : ℝ) ≤ 2 ^ 54 := by exact_mod_cast (le_abs_self Q).trans hQ.le
      have hQf : (Q : ℝ) * 2 ^ f ≤ 2 ^ 54 * 2 ^ f := mul_le_mul_of_nonneg_right hQ' (h2 f).le
      have hhalf : (N : ℝ) * 2 ^ a / 2 ^ 248 ≤ (N : ℝ) * 2 ^ a / 2 :=
        div_le_div_of_nonneg_left hX.le (by norm_num)
          (le_self_pow₀ (by norm_num) (by norm_num))
      have hup := (abs_lt.1 h).2
      have hXf : (N : ℝ) * 2 ^ a ≤ 2 ^ 55 * 2 ^ f := by
        have e55 : (2 : ℝ) ^ 55 = 2 * 2 ^ 54 := by rw [pow_succ']
        rw [e55, mul_assoc]
        linarith only [hQf, hhalf, hup]
      rw [hg, mul_comm ((2 : ℝ) ^ f)]
      exact hXf.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by norm_num)) (h2 f).le)
  exact absurd h (not_lt.2 (hbig.trans hlow))

/-- The case `n < 0`: `P` is `M^k` and `b = e·k`, so that `x^k = P·2^b`. -/
private theorem far_neg {P Q b f : ℤ} (hP : |Q * P| < 2 ^ 213)
    (h : |1 - (Q : ℝ) * 2 ^ f * ((P : ℝ) * 2 ^ b)| < 1 / 2 ^ 248) :
    (Q : ℝ) * 2 ^ f * ((P : ℝ) * 2 ^ b) = 1 := by
  have h2 : ∀ z : ℤ, (0 : ℝ) < 2 ^ z := fun z => zpow_pos (by norm_num) z
  have hprod : (Q : ℝ) * 2 ^ f * ((P : ℝ) * 2 ^ b) = ((Q * P : ℤ) : ℝ) * 2 ^ (f + b) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  rw [hprod] at h ⊢
  generalize hR : Q * P = R at hP h ⊢
  generalize hs : f + b = s at h ⊢
  have hsmall : (1 : ℝ) / 2 ^ 248 < 1 / 2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ < 2 ^ 248 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rcases le_or_gt 0 s with hs0 | hs0
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = j := ⟨s.toNat, by omega⟩
    have hcast : (1 : ℝ) - (R : ℝ) * 2 ^ (j : ℤ) = ((1 - R * 2 ^ j : ℤ) : ℝ) * 2 ^ (0 : ℤ) := by
      rw [zpow_natCast, zpow_zero]; push_cast; ring
    by_cases hK : 1 - R * 2 ^ j = 0
    · rw [hK, Int.cast_zero, zero_mul] at hcast
      exact (sub_eq_zero.1 hcast).symm
    exfalso
    have hlow := two_zpow_le_abs_mul _ 0 hK
    rw [← hcast, zpow_zero] at hlow
    linarith only [hlow, h, hsmall]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, s = -j := ⟨(-s).toNat, by omega⟩
    have hcast : (1 : ℝ) - (R : ℝ) * 2 ^ (-j : ℤ)
        = ((2 ^ j - R : ℤ) : ℝ) * 2 ^ (-j : ℤ) := by
      have : (2 : ℝ) ^ j * 2 ^ (-j : ℤ) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      push_cast
      rw [sub_mul, this]
    by_cases hK : 2 ^ j - R = 0
    · rw [hK, Int.cast_zero, zero_mul] at hcast
      exact (sub_eq_zero.1 hcast).symm
    exfalso
    have hlow := two_zpow_le_abs_mul _ (-j : ℤ) hK
    rw [← hcast] at hlow
    have hj : j ≤ 214 := by
      have hup := (abs_lt.1 h).2
      have hhalf : (1 : ℝ) / 2 < (R : ℝ) * 2 ^ (-j : ℤ) := by linarith only [hup, hsmall]
      have hR' : (R : ℝ) ≤ 2 ^ 213 := by exact_mod_cast (le_abs_self R).trans hP.le
      have h3 : (1 : ℝ) / 2 < 2 ^ 213 * 2 ^ (-j : ℤ) :=
        hhalf.trans_le (mul_le_mul_of_nonneg_right hR' (h2 _).le)
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h3
      have h4 : (2 : ℝ) ^ j < 2 ^ 214 := by
        have e214 : (2 : ℝ) ^ 214 = 2 * 2 ^ 213 := by rw [pow_succ']
        rw [e214]; linarith only [h3]
      exact ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h4).le
    have hjlow : (1 : ℝ) / 2 ^ 248 ≤ 2 ^ (-j : ℤ) := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith only [hlow, h, hjlow]

/-- **`x^n` for `-3 ≤ n ≤ 4` is never within `2^-248·x^n` of a 54-bit number it is not**: for a
positive binary64 value `x` and `Q·2^f` with `|Q| < 2^54`. -/
theorem zpow_far54 {x : ℝ} (hx : OnGrid x) (hpos : 0 < x) {n : ℤ} (hn1 : -3 ≤ n) (hn2 : n ≤ 4)
    {Q f : ℤ} (hQ : |Q| < 2 ^ 54) (h : |x ^ n - Q * 2 ^ f| < x ^ n / 2 ^ 248) :
    x ^ n = Q * 2 ^ f := by
  obtain ⟨M, e, hxe, hM, -⟩ := hx
  have h2 : ∀ z : ℤ, (0 : ℝ) < 2 ^ z := fun z => zpow_pos (by norm_num) z
  have hM0 : 0 < M := by
    have hMr : (0 : ℝ) < M := pos_of_mul_pos_left (hxe ▸ hpos) (h2 e).le
    exact_mod_cast hMr
  have hMlt : M < 2 ^ 53 := (le_abs_self M).trans_lt hM
  have hpow : ∀ k : ℕ, x ^ k = ((M ^ k : ℤ) : ℝ) * 2 ^ (e * k) := fun k => by
    rw [hxe, mul_pow, zpow_mul, zpow_natCast]; push_cast; ring
  have hMk : ∀ k m : ℕ, k ≤ m → M ^ k ≤ (2 ^ 53) ^ m := fun k m hkm =>
    (pow_le_pow_left₀ hM0.le hMlt.le k).trans (pow_le_pow_right₀ (by norm_num) hkm)
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    have hk : k ≤ 4 := by omega
    have hN : M ^ k < 2 ^ 212 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [pow_zero]; exact one_lt_pow₀ (by norm_num) (by norm_num)
      · calc M ^ k < (2 ^ 53) ^ k := pow_lt_pow_left₀ hMlt hM0.le (by omega)
          _ ≤ (2 ^ 53) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
          _ = 2 ^ 212 := by rw [← pow_mul]
    rw [zpow_natCast, hpow] at h ⊢
    exact far_nonneg (pow_pos hM0 k) hN hQ h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
    have hk : k ≤ 3 := by omega
    have hxk : (0 : ℝ) < x ^ k := pow_pos hpos k
    rw [zpow_neg, zpow_natCast] at h ⊢
    have hP : |Q * M ^ k| < 2 ^ 213 := by
      rw [abs_mul, abs_of_pos (pow_pos hM0 k)]
      calc |Q| * M ^ k ≤ |Q| * (2 ^ 53) ^ 3 :=
            mul_le_mul_of_nonneg_left (hMk k 3 hk) (abs_nonneg Q)
        _ < 2 ^ 54 * (2 ^ 53) ^ 3 := mul_lt_mul_of_pos_right hQ (by positivity)
        _ = 2 ^ 213 := by rw [← pow_mul, ← pow_add]
    have hmul : |1 - (Q : ℝ) * 2 ^ f * x ^ k| < 1 / 2 ^ 248 := by
      have h3 := mul_lt_mul_of_pos_right h hxk
      have hl : |(x ^ k)⁻¹ - (Q : ℝ) * 2 ^ f| * x ^ k = |1 - (Q : ℝ) * 2 ^ f * x ^ k| := by
        conv_lhs => arg 2; rw [← abs_of_pos hxk]
        rw [← abs_mul, sub_mul, inv_mul_cancel₀ hxk.ne']
      have hr : (x ^ k)⁻¹ / 2 ^ 248 * x ^ k = 1 / 2 ^ 248 := by
        rw [div_mul_eq_mul_div, inv_mul_cancel₀ hxk.ne']
      rwa [hl, hr] at h3
    rw [hpow] at hmul hxk ⊢
    have key := far_neg hP hmul
    exact inv_eq_of_mul_eq_one_left key

end Mathri.Pow
