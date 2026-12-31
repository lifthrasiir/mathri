/-
The bisection over words: where the comparison is right but for 3 ulp, the word found is within 4 ulp of the root (`bsF_ok`, `inv_close`).
-/
module

public import Mathri.Special.GammaIncInv.F64.IrC
public import Mathri.F64.Interval
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem wordVal_zero : wordVal 0 = 0 := by simp [wordVal]

theorem wordVal_pos {n : ℕ} (h : 0 < n) : 0 < wordVal n := by
  have := wordVal_lt h; rwa [wordVal_zero] at this

theorem wordVal_nonneg (n : ℕ) : 0 ≤ wordVal n := by
  have := wordVal_le (Nat.zero_le n); rwa [wordVal_zero] at this

/-- The largest word, as a number. -/
def cap : ℕ := 0x4790000000000000

/-- Below `n + K` and not below `n`, but for 3 ulp. -/
def Inv (X : ℝ) (n K : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ cap ∧ wordVal n * (1 - 29 / 10 / 2 ^ 53) ≤ X ∧ X ≤ wordVal (n + K) * (1 + 29 / 10 / 2 ^ 53)

/-- What the comparison `c` says of the words `lo ≤ m ≤ cap`. -/
def Cmp (X : ℝ) (lo : ℕ) (c : BitVec 64 → Bool) : Prop := ∀ m : BitVec 64, lo ≤ m.toNat → m.toNat ≤ cap →
  (c m = true → X ≤ wordVal m.toNat * (1 + 29 / 10 / 2 ^ 53)) ∧ (c m = false → wordVal m.toNat * (1 - 29 / 10 / 2 ^ 53) ≤ X)

variable {X : ℝ} {c : BitVec 64 → Bool} {lo : ℕ}

theorem bs1_ok (hX : X ≤ wordVal cap) (hc : Cmp X lo c) {n k : BitVec 64} {i : ℕ} (hl : lo ≤ n.toNat) (hi : i ≤ 63) (hk : k.toNat = 2 ^ i) (h : Inv X n.toNat (2 ^ (i + 1))) :
    lo ≤ (bs1 c n k).toNat ∧ Inv X (bs1 c n k).toNat (2 ^ i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ki : 2 ^ i ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) hi
  have k1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have e : (n + k).toNat = n.toNat + 2 ^ i := by
    rw [BitVec.toNat_add, hk]; unfold cap at h2; exact Nat.mod_eq_of_lt (by omega)
  have p : n.toNat + 2 ^ (i + 1) = n.toNat + 2 ^ i + 2 ^ i := by ring
  rw [p] at h4
  unfold bs1 wCap
  simp only
  by_cases c1 : (0x4790000000000000#64).ult (n + k) = true
  · rw [ite_eq_left c1]
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, e] at c1
    have c1' : cap ≤ n.toNat + 2 ^ i := le_of_lt c1
    refine ⟨hl, h1, h2, h3, (hX.trans (wordVal_le c1')).trans (le_mul_of_one_le_right (wordVal_nonneg _) (by norm_num))⟩
  · rw [ite_eq_right c1]
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, e] at c1
    have c1' : n.toNat + 2 ^ i ≤ cap := not_lt.1 c1
    have H := hc (n + k) (by omega) (by omega)
    rw [e] at H
    cases c2 : c (n + k)
    · rw [ite_eq_right (by decide), e]; exact ⟨by omega, by omega, c1', H.2 c2, h4⟩
    · rw [ite_eq_left rfl]; exact ⟨hl, h1, h2, h3, H.1 c2⟩

theorem bsF_ok (hX : X ≤ wordVal cap) (hc : Cmp X lo c) :
    ∀ (j : ℕ) {n k : BitVec 64} {i : ℕ}, lo ≤ n.toNat → i ≤ 63 → 2 ^ j ≤ i + 1 → k.toNat = 2 ^ i → Inv X n.toNat (2 ^ (i + 1)) →
      lo ≤ (bsF c j n k).toNat ∧ Inv X (bsF c j n k).toNat (2 ^ (i + 1 - 2 ^ j))
  | 0, n, k, i, hl, hi, _, hk, h => bs1_ok hX hc hl hi hk h
  | j + 1, n, k, i, hl, hi, hj, hk, h => by
    have p : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have p1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨l1, h1⟩ := bsF_ok hX hc j hl hi (by omega) hk h
    have := bsF_ok hX hc j (n := bsF c j n k) (k := k >>> (2 ^ j)) (i := i - 2 ^ j) l1 (by omega) (by omega)
      (by rw [BitVec.toNat_ushiftRight, hk, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by norm_num)])
      (by rw [show i - 2 ^ j + 1 = i + 1 - 2 ^ j by omega]; exact h1)
    rw [show i + 1 - 2 ^ (j + 1) = i - 2 ^ j + 1 - 2 ^ j by omega]
    exact this

/-- The next word is an ulp away. -/
theorem word_next {n : ℕ} (h1 : 1 ≤ n) (hX : wordVal n ≤ X) : wordVal (n + 1) ≤ wordVal n + ulp X := by
  have w0 : 0 < wordVal n := wordVal_pos (by omega)
  obtain ⟨c, c1, c2, -, c4⟩ := ulp_spec X
  rw [c2]
  by_cases hs : n + 1 < 2 ^ 52
  · unfold wordVal
    rw [ite_eq_left hs, ite_eq_left (by omega)]
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) c1
    push_cast; linarith only [this]
  · by_cases hn : n < 2 ^ 52
    · have e : n = 2 ^ 52 - 1 := by omega
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) c1
      have e1 : wordVal (n + 1) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
        rw [e]; unfold wordVal; rw [ite_eq_right (by norm_num)]; unfold wordAbs; norm_num
      have e2 : wordVal n = (2 ^ 52 - 1) * 2 ^ (-1074 : ℤ) := by
        rw [e]; unfold wordVal; rw [ite_eq_left (by norm_num)]; norm_num
      rw [e1, e2]; linarith only [this]
    · have hw : wordVal n = wordAbs n := by unfold wordVal; rw [ite_eq_right hn]
      have hw1 : wordVal (n + 1) = wordAbs (n + 1) := by unfold wordVal; rw [ite_eq_right hs]
      have b := c4 _ (((wordAbs_bounds n).1.trans (by rw [← hw]; exact hX)).trans (le_abs_self X))
      have g := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show ((n / 2 ^ 52 : ℕ) : ℤ) - 1075 ≤ c by omega)
      rw [hw, hw1]
      refine le_trans ?_ (add_le_add le_rfl g)
      unfold wordAbs
      by_cases hc : n % 2 ^ 52 + 1 < 2 ^ 52
      · rw [show (n + 1) / 2 ^ 52 = n / 2 ^ 52 by omega, show (n + 1) % 2 ^ 52 = n % 2 ^ 52 + 1 by omega]
        refine le_of_eq ?_
        push_cast; ring
      · rw [show (n + 1) / 2 ^ 52 = n / 2 ^ 52 + 1 by omega, show (n + 1) % 2 ^ 52 = 0 by omega, show n % 2 ^ 52 = 2 ^ 52 - 1 by omega]
        generalize n / 2 ^ 52 = E
        rw [show (((E + 1 : ℕ) : ℤ) - 1075) = ((E : ℤ) - 1075) + 1 by push_cast; ring, zpow_add₀ (by norm_num)]
        refine le_of_eq ?_
        norm_num
        ring

/-- **The word found.** -/
theorem inv_close {n : ℕ} (h : Inv X n 1) : |wordVal n - X| ≤ 4 * ulp X := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have w0 : 0 < wordVal n := wordVal_pos (by omega)
  have X0 : 0 < X := lt_of_lt_of_le (mul_pos w0 (by norm_num)) h3
  have ug := ulp_ge X
  rw [abs_of_pos X0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at ug
  have u0 : 0 < ulp X := lt_of_lt_of_le (by positivity) ug
  rcases le_total (wordVal n) X with h | h
  · have := word_next h1 h
    rw [abs_of_nonpos (by linarith only [h])]
    have h5 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 + 29 / 10 / 2 ^ 53 by norm_num)
    linarith only [h4, h5, ug, h, u0]
  · rw [abs_of_nonneg (by linarith only [h])]
    linarith only [h3, h, ug, X0]

end Mathri.Special.GammaIncInv.F64
