/-
The table point of the two-stage binary64 `atan2` and `atan2pi` from the words of the operands. For a
normal word `w`, `lg w = w/2^42 + corr[w/2^45 mod 128]` is `1024·(log2(value) + 1023)` within `3`
(`z2_lg`; the correction of the 7 leading bits is checked against 1024th powers, for every 10 leading
bits, by the kernel). For `a ≤ b` it gives `D = lg b - lg a` and the row `j = (D + 16)/32` of
`t ≈ 2^(-j/32)`: the quotient `Q = a/b` is within `t/65` of `t` (`z2_near`), and from row 225 on, where
the table holds `t = 0`, `Q ≤ 1/128` (`z2_far`).
-/
module

public import Mathri.F64.Word
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64

set_option exponentiation.threshold 50000

/-- `1024·(log2(1 + x) - x)` at the middles of 128 cells of `[0, 1]`, rounded. -/
def z2Corr : List (BitVec 64) := [2, 5, 9, 12, 15, 18, 21, 24, 27, 30, 32, 35, 38, 40, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 64, 66, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 87, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 87, 87, 87, 86, 86, 86, 85, 85, 84, 84, 83, 82, 82, 81, 80, 79, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 68, 67, 66, 65, 63, 62, 61, 59, 58, 57, 55, 54, 52, 51, 49, 47, 46, 44, 42, 41, 39, 37, 35, 34, 32, 30, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 3, 1]

/-- The correction for the 10 leading bits `i`. -/
def z2C (i : ℕ) : ℕ := (z2Corr.getD (i / 8) 0).toNat

/-- `lg` of a word. -/
def z2Lg (w : ℕ) : ℕ := w / 2 ^ 42 + (z2Corr.getD (w / 2 ^ 45 % 128) 0).toNat

private theorem z2_chk : ((List.range 1024).all fun i =>
    decide (2 ^ (10240 + (i + z2C i)) ≤ (1024 + i) ^ 1024 * 2 ^ 3) &&
      decide ((1025 + i) ^ 1024 ≤ 2 ^ (10240 + (i + z2C i) + 3)) && decide (z2C i ≤ 100)) = true := by
  decide +kernel

private theorem z2_i {i : ℕ} (hi : i < 1024) :
    2 ^ (10240 + (i + z2C i)) ≤ (1024 + i) ^ 1024 * 2 ^ 3 ∧
      (1025 + i) ^ 1024 ≤ 2 ^ (10240 + (i + z2C i) + 3) ∧ z2C i ≤ 100 := by
  have := List.all_eq_true.1 z2_chk i (List.mem_range.2 hi)
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this

private theorem z2_pow1 {N M P c k q : ℕ} (h : 2 ^ P ≤ c ^ N * q) (m : c * 2 ^ k ≤ M) :
    2 ^ (P + k * N) ≤ M ^ N * q := by
  calc 2 ^ (P + k * N) = 2 ^ P * (2 ^ k) ^ N := by rw [pow_add, pow_mul]
    _ ≤ c ^ N * q * (2 ^ k) ^ N := Nat.mul_le_mul_right _ h
    _ = (c * 2 ^ k) ^ N * q := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m _)

private theorem z2_pow2 {N M P c k : ℕ} (h : c ^ N ≤ 2 ^ P) (m : M ≤ c * 2 ^ k) :
    M ^ N ≤ 2 ^ (P + k * N) := by
  calc M ^ N ≤ (c * 2 ^ k) ^ N := Nat.pow_le_pow_left m _
    _ = c ^ N * (2 ^ k) ^ N := by rw [mul_pow]
    _ ≤ 2 ^ P * (2 ^ k) ^ N := Nat.mul_le_mul_right _ h
    _ = _ := by rw [pow_add, pow_mul]

private theorem z2_exp {Y : ℝ} {P n : ℕ} {e : ℤ} (r1 : (2 : ℝ) ^ P ≤ Y * 2 ^ 3)
    (r2 : Y ≤ 2 ^ (P + 3)) (hn : (P : ℤ) + e = n - 1047552) :
    (2 : ℝ) ^ ((n : ℤ) - 1047552 - 3) ≤ Y * 2 ^ e ∧ Y * 2 ^ e ≤ (2 : ℝ) ^ ((n : ℤ) - 1047552 + 3) := by
  have hp := two_zpow_pos e
  rw [← zpow_natCast] at r1 r2
  constructor
  · have k := mul_le_mul_of_nonneg_right r1 hp.le
    rw [← zpow_add₀ (by norm_num), hn] at k
    rw [zpow_sub₀ (by norm_num) _ (3 : ℤ), div_le_iff₀ (by positivity)]
    refine k.trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ (3 : ℤ) = 2 ^ 3 by norm_num]; ring
  · have k := mul_le_mul_of_nonneg_right r2 hp.le
    rw [← zpow_add₀ (by norm_num)] at k
    refine k.trans (le_of_eq ?_)
    congr 1; push_cast; linarith only [hn]

/-- **`lg`** is `1024·log2` within `3`. -/
theorem z2_lg (w : ℕ) :
    (2 : ℝ) ^ ((z2Lg w : ℤ) - 1047552 - 3) ≤ wordAbs w ^ 1024 ∧
      wordAbs w ^ 1024 ≤ (2 : ℝ) ^ ((z2Lg w : ℤ) - 1047552 + 3) := by
  set m := w % 2 ^ 52 with hm
  set E := w / 2 ^ 52 with hE
  set i := m / 2 ^ 42 with hi
  have hi1 : i < 1024 := by omega
  obtain ⟨h1, h2, -⟩ := z2_i hi1
  have hL : z2Lg w = 1024 * E + (i + z2C i) := by
    unfold z2Lg z2C
    rw [show w / 2 ^ 45 % 128 = i / 8 by omega]; omega
  set L := i + z2C i
  have m1 : (1024 + i) * 2 ^ 42 ≤ 2 ^ 52 + m := by omega
  have m2 : 2 ^ 52 + m ≤ (1025 + i) * 2 ^ 42 := by omega
  have hv : wordAbs w ^ 1024 = ((2 ^ 52 + m : ℕ) : ℝ) ^ 1024 * 2 ^ (1024 * ((E : ℤ) - 1075)) := by
    unfold wordAbs
    rw [← hm, ← hE, mul_pow, ← zpow_natCast (2 ^ _ : ℝ), ← zpow_mul]
    congr 2
    push_cast; ring
  have n1 := z2_pow1 (k := 42) h1 m1
  have n2 := z2_pow2 (k := 42) h2 m2
  rw [show 10240 + L + 3 + 42 * 1024 = 10240 + L + 42 * 1024 + 3 by omega] at n2
  have r1 : (2 : ℝ) ^ (10240 + L + 42 * 1024) ≤ ((2 ^ 52 + m : ℕ) : ℝ) ^ 1024 * 2 ^ 3 := by
    exact_mod_cast n1
  have r2 : ((2 ^ 52 + m : ℕ) : ℝ) ^ 1024 ≤ 2 ^ (10240 + L + 42 * 1024 + 3) := by exact_mod_cast n2
  rw [hv]
  exact z2_exp r1 r2 (by rw [hL]; push_cast; ring)

/-- `lg b - lg a`, or `0`. -/
def z2D (wa wb : ℕ) : ℕ := z2Lg wb - z2Lg wa

/-- `lg` is monotone up to `6`. -/
theorem z2_lg_le {wa wb : ℕ} (hab : wordAbs wa ≤ wordAbs wb) : z2Lg wa ≤ z2Lg wb + 6 := by
  have a1 := (z2_lg wa).1
  have b2 := (z2_lg wb).2
  have := (a1.trans (pow_le_pow_left₀ (wordAbs_pos wa).le hab _)).trans b2
  have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  omega

/-- `X = Q^32·2^j`: its 32nd power is between `2^-21` and `2^22`. -/
private theorem z2_X {wa wb j : ℕ} (hab : wordAbs wa ≤ wordAbs wb) (hj : j = (z2D wa wb + 16) / 32) :
    (1 : ℝ) / 2 ^ 21 ≤ ((wordAbs wa / wordAbs wb) ^ 32 * 2 ^ j) ^ 32 ∧
      ((wordAbs wa / wordAbs wb) ^ 32 * 2 ^ j) ^ 32 ≤ (2 : ℝ) ^ 22 := by
  obtain ⟨a1, a2⟩ := z2_lg wa
  obtain ⟨b1, b2⟩ := z2_lg wb
  have hb := wordAbs_pos wb
  have ha := wordAbs_pos wa
  set A := wordAbs wa
  set B := wordAbs wb
  have hb' : 0 < B ^ 1024 := by positivity
  have hQ1 : A ^ 1024 ≤ B ^ 1024 := pow_le_pow_left₀ ha.le hab _
  have e : ((A / B) ^ 32 * 2 ^ j) ^ 32 = A ^ 1024 * 2 ^ (32 * (j : ℤ)) / B ^ 1024 := by
    rw [mul_pow, ← pow_mul, div_pow, ← pow_mul, show 32 * (j : ℤ) = ((j * 32 : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast]
    ring
  have hp := two_zpow_pos (32 * (j : ℤ))
  -- the distance of the logarithms
  have hd : (z2Lg wb : ℤ) - z2Lg wa ≤ 32 * j + 15 := by unfold z2D at hj; omega
  have hd2 : (z2Lg wa : ℤ) - z2Lg wb ≤ 6 := by have := z2_lg_le hab; omega
  have hd3 : 32 * (j : ℤ) - 16 ≤ z2Lg wb - z2Lg wa ∨ j = 0 := by
    unfold z2D at hj; omega
  rw [e]
  constructor
  · rw [le_div_iff₀ hb']
    calc (1 : ℝ) / 2 ^ 21 * B ^ 1024 ≤ 2 ^ (-21 : ℤ) * 2 ^ ((z2Lg wb : ℤ) - 1047552 + 3) := by
          rw [show (1 : ℝ) / 2 ^ 21 = 2 ^ (-21 : ℤ) by norm_num]
          exact mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = 2 ^ (-21 + ((z2Lg wb : ℤ) - 1047552 + 3)) := (zpow_add₀ (by norm_num) _ _).symm
      _ ≤ 2 ^ (((z2Lg wa : ℤ) - 1047552 - 3) + 32 * (j : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ ((z2Lg wa : ℤ) - 1047552 - 3) * 2 ^ (32 * (j : ℤ)) := zpow_add₀ (by norm_num) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right a1 hp.le
  · rw [div_le_iff₀ hb']
    rcases hd3 with h | h
    · calc A ^ 1024 * 2 ^ (32 * (j : ℤ)) ≤ 2 ^ ((z2Lg wa : ℤ) - 1047552 + 3) * 2 ^ (32 * (j : ℤ)) :=
            mul_le_mul_of_nonneg_right a2 hp.le
        _ = 2 ^ (((z2Lg wa : ℤ) - 1047552 + 3) + 32 * (j : ℤ)) := (zpow_add₀ (by norm_num) _ _).symm
        _ ≤ 2 ^ (22 + ((z2Lg wb : ℤ) - 1047552 - 3)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 ^ (22 : ℤ) * 2 ^ ((z2Lg wb : ℤ) - 1047552 - 3) := zpow_add₀ (by norm_num) _ _
        _ = 2 ^ 22 * 2 ^ ((z2Lg wb : ℤ) - 1047552 - 3) := by norm_cast
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by positivity)
    · rw [h, Nat.cast_zero, mul_zero, zpow_zero, mul_one]
      refine hQ1.trans ?_
      nlinarith only [hb']

/-- **The table point**: `t` close to `2^(-j/32)`. -/
theorem z2_near {wa wb j : ℕ} {t : ℝ} (hab : wordAbs wa ≤ wordAbs wb)
    (hj : j = (z2D wa wb + 16) / 32) (ht : 0 < t) (h1 : 1 - 1 / 2 ^ 13 ≤ t ^ 32 * 2 ^ j)
    (h2 : t ^ 32 * 2 ^ j ≤ 1 + 1 / 2 ^ 13) :
    |wordAbs wa / wordAbs wb - t| ≤ t / 65 := by
  obtain ⟨x1, x2⟩ := z2_X hab hj
  have hQ0 : 0 < wordAbs wa / wordAbs wb := div_pos (wordAbs_pos _) (wordAbs_pos _)
  set Q := wordAbs wa / wordAbs wb
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  rw [abs_le]
  constructor
  · by_contra hc
    have hc' : Q ≤ 64 / 65 * t := by linarith only [hc]
    have k1 : Q ^ 32 * 2 ^ j ≤ (64 / 65) ^ 32 * (1 + 1 / 2 ^ 13) := by
      calc Q ^ 32 * 2 ^ j ≤ (64 / 65 * t) ^ 32 * 2 ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ0.le hc' _) h2j.le
        _ = (64 / 65) ^ 32 * (t ^ 32 * 2 ^ j) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have k2 := pow_le_pow_left₀ (by positivity) k1 32
    have k3 : ((64 / 65 : ℝ) ^ 32 * (1 + 1 / 2 ^ 13)) ^ 32 < 1 / 2 ^ 21 := by
      norm_num
    exact absurd (x1.trans k2) (not_le.2 k3)
  · by_contra hc
    have hc' : 66 / 65 * t ≤ Q := by linarith only [hc]
    have k1 : (66 / 65) ^ 32 * (1 - 1 / 2 ^ 13) ≤ Q ^ 32 * 2 ^ j := by
      calc _ ≤ (66 / 65) ^ 32 * (t ^ 32 * 2 ^ j) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (66 / 65 * t) ^ 32 * 2 ^ j := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc' _) h2j.le
    have k2 := pow_le_pow_left₀ (by norm_num) k1 32
    have k3 : (2 : ℝ) ^ 22 < ((66 / 65 : ℝ) ^ 32 * (1 - 1 / 2 ^ 13)) ^ 32 := by
      norm_num
    exact absurd (k2.trans x2) (not_le.2 k3)

/-- **The last rows**: `Q ≤ 1/128`. -/
theorem z2_far {wa wb j : ℕ} (hab : wordAbs wa ≤ wordAbs wb) (hj : j = (z2D wa wb + 16) / 32)
    (h : 225 ≤ j) : wordAbs wa / wordAbs wb ≤ 1 / 128 := by
  obtain ⟨-, x2⟩ := z2_X hab hj
  have hQ0 : 0 < wordAbs wa / wordAbs wb := div_pos (wordAbs_pos _) (wordAbs_pos _)
  set Q := wordAbs wa / wordAbs wb
  by_contra hc
  have hc' : 1 / 128 ≤ Q := by linarith only [hc]
  have k1 : (2 : ℝ) ≤ Q ^ 32 * 2 ^ j := by
    calc (2 : ℝ) = (1 / 128) ^ 32 * 2 ^ 225 := by norm_num
      _ ≤ Q ^ 32 * 2 ^ j := mul_le_mul (pow_le_pow_left₀ (by norm_num) hc' _)
          (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)
  have k2 := pow_le_pow_left₀ (by norm_num) k1 32
  exact absurd (k2.trans x2) (not_le.2 (by norm_num))

/-- `Q ≥ 2^-60` where the distance is in the first stage's range. -/
theorem z2_low {wa wb j : ℕ} (hab : wordAbs wa ≤ wordAbs wb) (hj : j = (z2D wa wb + 16) / 32)
    (h : j ≤ 1792) : 1 / 2 ^ 60 ≤ wordAbs wa / wordAbs wb := by
  obtain ⟨x1, -⟩ := z2_X hab hj
  have hQ0 : 0 < wordAbs wa / wordAbs wb := div_pos (wordAbs_pos _) (wordAbs_pos _)
  set Q := wordAbs wa / wordAbs wb
  by_contra hc
  have hc' : Q ≤ 1 / 2 ^ 60 := by linarith only [hc]
  have k1 : Q ^ 32 * 2 ^ j ≤ 1 / 2 := by
    calc Q ^ 32 * 2 ^ j ≤ (1 / 2 ^ 60) ^ 32 * 2 ^ 1792 :=
          mul_le_mul (pow_le_pow_left₀ hQ0.le hc' _) (pow_le_pow_right₀ (by norm_num) h)
            (by positivity) (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have k2 := pow_le_pow_left₀ (by positivity) k1 32
  exact absurd (x1.trans k2) (not_le.2 (by norm_num))

theorem z2Corr_le (k : ℕ) (hk : k < 128) : (z2Corr.getD k 0).toNat ≤ 100 := by
  have := (z2_i (i := 8 * k) (by omega)).2.2
  unfold z2C at this
  rwa [Nat.mul_div_cancel_left _ (by norm_num)] at this

/-- A table point is not small. -/
theorem z2_t_lo {t : ℝ} {j : ℕ} (ht : 0 < t) (hj : j < 225) (h1 : 1 - 1 / 2 ^ 13 ≤ t ^ 32 * 2 ^ j) :
    1 / 2 ^ 10 ≤ t := by
  by_contra hc
  have hc' : t ≤ 1 / 2 ^ 10 := by linarith only [hc]
  have k1 : t ^ 32 * 2 ^ j ≤ (1 / 2 ^ 10) ^ 32 * 2 ^ 225 :=
    mul_le_mul (pow_le_pow_left₀ ht.le hc' _) (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity) (by positivity)
  exact absurd (h1.trans k1) (not_le.2 (by norm_num))

end Mathri.Atan2
