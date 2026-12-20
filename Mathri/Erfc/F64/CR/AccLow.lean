/-
`erfc_cr`'s accurate path below `7/16`, from the cell of `|erf x|` (`Mathri.Erf.eaN`): every point
of the grid (`Mathri.F64.g54`) in `[1/2, 2)` is `1 ± (a point of the grid below 1)`, so the cell of
`erf |x|` gives the cell of `erfc x = 1 ∓ erf |x|` (`ecLow_spec`): for `x > 0`
`n' = 1023·2^53 - 1 - ⌊b/2^(1022 - K)⌋`, for `x < 0` `n' = 1023·2^53 + ⌊b/2^(1023 - K)⌋`, where
`n = K·2^53 + (b - 2^53)`.
-/
module

public import Mathri.F64.CellRound

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64

set_option exponentiation.threshold 2000

/-- The cell of `erfc x` from the cell `n` of `erf |x|` and the sign of `x`. -/
def ecLow (n : ℕ) (neg : Bool) : ℕ :=
  if neg then 1023 * 2 ^ 53 + (2 ^ 53 + n % 2 ^ 53) / 2 ^ (1023 - n / 2 ^ 53)
  else 1023 * 2 ^ 53 - 1 - (2 ^ 53 + n % 2 ^ 53) / 2 ^ (1022 - n / 2 ^ 53)

/-- `e` strictly inside the cell `n` lies strictly inside `(k·2^-t, (k+1)·2^-t)`, `k = ⌊b/2^j⌋`, when
the cell is `2^j` times finer (`j = t - 1076 + K`). -/
private theorem coarse {n : ℕ} {e : ℝ} {t : ℕ} (hK : 1 ≤ n / 2 ^ 53) (hKt : n / 2 ^ 53 ≤ 1076 - t)
    (h1 : g54 n < e) (h2 : e < g54 (n + 1)) :
    ((2 ^ 53 + n % 2 ^ 53) / 2 ^ (1076 - t - n / 2 ^ 53) : ℕ) * (2 : ℝ) ^ (-(t : ℤ)) < e ∧
      e < (((2 ^ 53 + n % 2 ^ 53) / 2 ^ (1076 - t - n / 2 ^ 53) : ℕ) + 1) * (2 : ℝ) ^ (-(t : ℤ)) := by
  set K := n / 2 ^ 53
  set b := 2 ^ 53 + n % 2 ^ 53
  set j := 1076 - t - K
  have hb1 : 2 ^ 53 ≤ b := by omega
  have hb2 : b < 2 ^ 54 := by have := Nat.mod_lt n (show 0 < 2 ^ 53 by positivity); omega
  have en : n = K * 2 ^ 53 + (b - 2 ^ 53) := by have := Nat.div_add_mod n (2 ^ 53); omega
  have en1 : n + 1 = K * 2 ^ 53 + (b + 1 - 2 ^ 53) := by omega
  rw [en, g54_pt hK hb1 hb2.le] at h1
  rw [en1, g54_pt hK (by omega) (by omega)] at h2
  have hs : (2 : ℝ) ^ ((K : ℤ) - 1076) = 2 ^ (-(t : ℤ)) / 2 ^ (j : ℕ) := by
    rw [← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1
    rw [show j = 1076 - t - K from rfl, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hs] at h1 h2
  set k := b / 2 ^ j
  have hk1 : k * 2 ^ j ≤ b := Nat.div_mul_le_self b _
  have hk2 : b + 1 ≤ (k + 1) * 2 ^ j := by
    have := Nat.lt_div_mul_add (a := b) (show 0 < 2 ^ j by positivity)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  have hk1' : (k : ℝ) * 2 ^ j ≤ b := by exact_mod_cast hk1
  have hk2' : (b : ℝ) + 1 ≤ ((k : ℝ) + 1) * 2 ^ j := by exact_mod_cast hk2
  have ht : (0 : ℝ) < 2 ^ (-(t : ℤ)) := zpow_pos (by norm_num) _
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  constructor
  · calc (k : ℝ) * 2 ^ (-(t : ℤ)) = ((k : ℝ) * 2 ^ j) * (2 ^ (-(t : ℤ)) / 2 ^ j) := by field_simp
      _ ≤ b * (2 ^ (-(t : ℤ)) / 2 ^ j) := by gcongr
      _ < e := h1
  · calc e < ((b : ℝ) + 1) * (2 ^ (-(t : ℤ)) / 2 ^ j) := by push_cast at h2; exact h2
      _ ≤ (((k : ℝ) + 1) * 2 ^ j) * (2 ^ (-(t : ℤ)) / 2 ^ j) := by gcongr
      _ = _ := by field_simp

/-- **The cell of `erfc x` from the cell of `erf |x|`.** -/
theorem ecLow_spec {n : ℕ} {e : ℝ} (neg : Bool) (hK : 1 ≤ n / 2 ^ 53) (h1 : g54 n < e)
    (h2 : e < g54 (n + 1)) (he : e < if neg then 1 else 1 / 2) :
    ecLow n neg < 2 ^ 63 ∧ g54 (ecLow n neg) < (if neg then 1 + e else 1 - e) ∧
      (if neg then 1 + e else 1 - e) < g54 (ecLow n neg + 1) := by
  have he0 : 0 < e := by
    have : (0 : ℝ) ≤ g54 n := by unfold g54; split_ifs <;> positivity
    linarith only [this, h1]
  set K := n / 2 ^ 53 with hKd
  have hlo : (2 : ℝ) ^ ((K : ℤ) - 1023) ≤ g54 n := by
    have hb1 : 2 ^ 53 ≤ 2 ^ 53 + n % 2 ^ 53 := by omega
    have hb2 : 2 ^ 53 + n % 2 ^ 53 ≤ 2 ^ 54 := by have := Nat.mod_lt n (show 0 < 2 ^ 53 by positivity); omega
    have en : n = K * 2 ^ 53 + ((2 ^ 53 + n % 2 ^ 53) - 2 ^ 53) := by
      have := Nat.div_add_mod n (2 ^ 53); omega
    rw [en, g54_pt hK hb1 hb2]
    have : (2 : ℝ) ^ ((K : ℤ) - 1023) = 2 ^ 53 * 2 ^ ((K : ℤ) - 1076) := by
      rw [show ((K : ℤ) - 1023) = 53 + ((K : ℤ) - 1076) by ring, zpow_add₀ (by norm_num)]; norm_num
    rw [this]
    gcongr
    exact_mod_cast hb1
  cases neg with
  | true =>
    simp only [ite_true] at he ⊢
    have hK2 : K ≤ 1022 := by
      by_contra h
      have : (1 : ℝ) ≤ 2 ^ ((K : ℤ) - 1023) := one_le_zpow₀ (by norm_num) (by omega)
      linarith only [this, hlo, h1, he]
    obtain ⟨c1, c2⟩ := coarse (t := 53) hK (by omega) h1 h2
    rw [show 1076 - 53 - K = 1023 - K by omega] at c1 c2
    simp only [ecLow, ite_true, ← hKd]
    generalize (2 ^ 53 + n % 2 ^ 53) / 2 ^ (1023 - K) = k at c1 c2 ⊢
    have ht : (2 : ℝ) ^ (-(53 : ℕ) : ℤ) = 2 ^ ((1023 : ℕ) - 1076 : ℤ) := by norm_num
    have hk : k < 2 ^ 53 := by
      have : (k : ℝ) < 2 ^ 53 := by
        have := lt_trans c1 he
        rw [ht] at this; norm_num at this; linarith only [this]
      exact_mod_cast this
    have e1 : 1023 * 2 ^ 53 + k = 1023 * 2 ^ 53 + ((2 ^ 53 + k) - 2 ^ 53) := by omega
    have e2 : 1023 * 2 ^ 53 + k + 1 = 1023 * 2 ^ 53 + ((2 ^ 53 + k + 1) - 2 ^ 53) := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [e1, g54_pt (by norm_num) (by omega) (by omega)]
      rw [ht] at c1; push_cast at c1 ⊢; norm_num at c1 ⊢; linarith only [c1]
    · rw [e2, g54_pt (by norm_num) (by omega) (by omega)]
      rw [ht] at c2; push_cast at c2 ⊢; norm_num at c2 ⊢; linarith only [c2]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at he ⊢
    have hK2 : K ≤ 1021 := by
      by_contra h
      have : (1 / 2 : ℝ) ≤ 2 ^ ((K : ℤ) - 1023) := by
        rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith only [this, hlo, h1, he]
    obtain ⟨c1, c2⟩ := coarse (t := 54) hK (by omega) h1 h2
    rw [show 1076 - 54 - K = 1022 - K by omega] at c1 c2
    simp only [ecLow, Bool.false_eq_true, ite_false, ← hKd]
    generalize (2 ^ 53 + n % 2 ^ 53) / 2 ^ (1022 - K) = k at c1 c2 ⊢
    have ht : (2 : ℝ) ^ (-(54 : ℕ) : ℤ) = 2 ^ ((1022 : ℕ) - 1076 : ℤ) := by norm_num
    have hk : k < 2 ^ 53 := by
      have : (k : ℝ) < 2 ^ 53 := by
        have := lt_trans c1 he
        rw [ht] at this; norm_num at this; linarith only [this]
      exact_mod_cast this
    have e1 : 1023 * 2 ^ 53 - 1 - k = 1022 * 2 ^ 53 + ((2 ^ 54 - 1 - k) - 2 ^ 53) := by omega
    have e2 : 1023 * 2 ^ 53 - 1 - k + 1 = 1022 * 2 ^ 53 + ((2 ^ 54 - k) - 2 ^ 53) := by omega
    refine ⟨by omega, ?_, ?_⟩
    · have hc : ((2 ^ 54 - 1 - k : ℕ) : ℝ) + 1 + k = 2 ^ 54 := by
        exact_mod_cast (show 2 ^ 54 - 1 - k + 1 + k = 2 ^ 54 by omega)
      rw [e1, g54_pt (by norm_num) (by omega) (by omega)]
      rw [ht] at c2; norm_num at c2 hc ⊢; linarith only [c2, hc]
    · have hc : ((2 ^ 54 - k : ℕ) : ℝ) + k = 2 ^ 54 := by
        exact_mod_cast (show 2 ^ 54 - k + k = 2 ^ 54 by omega)
      rw [e2, g54_pt (by norm_num) (by omega) (by omega)]
      rw [ht] at c1; norm_num at c1 hc ⊢; linarith only [c1, hc]

end Mathri.Erfc
