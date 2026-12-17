/-
The polynomial path of the binary64 `expm1` on real numbers: the coefficient words lie within
`2^-55` of `2/(k + 3)!` (`emCs_ok`), Taylor's polynomial `x + x²/2 + x³/2·Q(x)` lies within
`|x|³·2^-70` of `e^x - 1` on `|x| ≤ 1/16` (`em_taylor`), and the error analysis of the pair
(`em_poly_core`): from the roundings of the program, `s + l` lies within
`δ = 3/2·2^-53·a³ + 3/2·2^-106·a + 2^-190` of `e^x - 1` (`a = |x|`), and the width
`w ≈ 2·2^-53·a³ + 4·2^-106·a` covers `δ` and the roundings of Ziv's test.
-/
module

public import Mathri.Expm1.F64.Horner
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset

set_option exponentiation.threshold 2000

/-- The targets `2/(k + 3)!`, `k = 0 … 9`. -/
noncomputable def emTs : List ℝ :=
  [2 / 6, 2 / 24, 2 / 120, 2 / 720, 2 / 5040, 2 / 40320, 2 / 362880, 2 / 3628800, 2 / 39916800,
    2 / 479001600]

private theorem coef1 {w : Nat} {q : ℚ} (h : decodes w q = true) {t : ℝ}
    (ht : |(q : ℝ) - t| ≤ 1 / 2 ^ 55) (ht1 : |t| ≤ 1 / 3) :
    Fin64 (d64 w) ∧ |val (d64 w) - t| ≤ 1 / 2 ^ 55 ∧ |t| ≤ 1 / 3 := by
  have := of_decodes h
  exact ⟨this.1, by rw [this.2]; exact ht, ht1⟩

set_option maxRecDepth 100000 in
/-- **The coefficient words.** -/
theorem emCs_ok : CoefOK emCs emTs := by
  refine ⟨coef1 (q := 6004799503160661 / 2 ^ 54) (by decide +kernel) ?_ ?_,
    coef1 (q := 6004799503160661 / 2 ^ 56) (by decide +kernel) ?_ ?_,
    coef1 (q := 4803839602528529 / 2 ^ 58) (by decide +kernel) ?_ ?_,
    coef1 (q := 6405119470038039 / 2 ^ 61) (by decide +kernel) ?_ ?_,
    coef1 (q := 7320136537186330 / 2 ^ 64) (by decide +kernel) ?_ ?_,
    coef1 (q := 7320136537186330 / 2 ^ 67) (by decide +kernel) ?_ ?_,
    coef1 (q := 6506788033054516 / 2 ^ 70) (by decide +kernel) ?_ ?_,
    coef1 (q := 5205430426443612 / 2 ^ 73) (by decide +kernel) ?_ ?_,
    coef1 (q := 7571535165736164 / 2 ^ 77) (by decide +kernel) ?_ ?_,
    coef1 (q := 5047690110490776 / 2 ^ 80) (by decide +kernel) ?_ ?_, trivial⟩ <;>
  · push_cast; rw [abs_le]; constructor <;> norm_num

/-- Taylor's polynomial: `e^x - 1` within `|x|³·2^-70` of `x + x²/2 + x³/2·Q(x)` on `|x| ≤ 1/16`. -/
theorem em_taylor {X : ℝ} (h1 : |X| ≤ 1 / 16) :
    |Real.exp X - 1 - (X + X ^ 2 / 2 + X ^ 3 / 2 * hR X emTs)| ≤ |X| ^ 3 / 2 ^ 70 := by
  have e1 := Real.exp_bound (x := X) (h1.trans (by norm_num)) (n := 13) (by norm_num)
  have hs : ∑ i ∈ range 13, X ^ i / (i.factorial : ℝ) = 1 + (X + X ^ 2 / 2 + X ^ 3 / 2 * hR X emTs) := by
    simp only [sum_range_succ, sum_range_zero, hR, emTs, Nat.factorial]
    push_cast
    ring
  rw [hs] at e1
  have ha0 := abs_nonneg X
  have h10 : |X| ^ 10 ≤ (1 / 16) ^ 10 := pow_le_pow_left₀ ha0 h1 10
  have hc : |X| ^ 13 * ((Nat.succ 13 : ℕ) / ((Nat.factorial 13 : ℕ) * (13 : ℕ)) : ℝ) ≤ |X| ^ 3 / 2 ^ 70 := by
    have hc1 : ((Nat.succ 13 : ℕ) / ((Nat.factorial 13 : ℕ) * (13 : ℕ)) : ℝ) * (1 / 16) ^ 10 ≤
        1 / 2 ^ 70 := by
      simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast; norm_num
    have hc0 : (0 : ℝ) ≤ ((Nat.succ 13 : ℕ) / ((Nat.factorial 13 : ℕ) * (13 : ℕ)) : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ |X| ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left h10 (mul_nonneg h3 hc0)
    rw [show |X| ^ 13 = |X| ^ 3 * |X| ^ 10 by ring]
    nlinarith only [this, hc1, h3]
  rw [show Real.exp X - 1 - (X + X ^ 2 / 2 + X ^ 3 / 2 * hR X emTs) =
    Real.exp X - (1 + (X + X ^ 2 / 2 + X ^ 3 / 2 * hR X emTs)) by ring]
  push_cast at e1 hc
  exact e1.trans hc

/-- **The error analysis of the polynomial path**, on real numbers. -/
theorem em_poly_core {X a P L S E M q Q n t l w y : ℝ} (hXa : |X| = a) (ha0 : 1 / 2 ^ 54 ≤ a)
    (ha1 : a ≤ 1 / 16)
    (hP : |P - X ^ 2 / 2| ≤ a ^ 2 / 2 ^ 54 + 1 / 2 ^ 200)
    (hL : L = X ^ 2 / 2 - P) (hE : E = X + P - S)
    (hEb : |E| ≤ a * (17 / 16) / 2 ^ 53 + 1 / 2 ^ 200)
    (hM : |M - X * P| ≤ a ^ 3 * (33 / 64) / 2 ^ 53 + 1 / 2 ^ 200)
    (hq : |q - Q| ≤ 3 / 2 ^ 55) (hQ : |Q| ≤ 16 / 45)
    (hn : |n - M * q| ≤ a ^ 3 * (1 / 5) / 2 ^ 53 + 1 / 2 ^ 200)
    (ht : |t - (L + n)| ≤ (a ^ 2 / 2 ^ 54 + a ^ 3 / 4) / 2 ^ 53 + 1 / 2 ^ 200)
    (htb : |t| ≤ a ^ 2 / 2 ^ 54 + a ^ 3 / 4)
    (hl : |l - (E + t)| ≤ (a * (17 / 16) / 2 ^ 53 + a ^ 2 / 2 ^ 54 + a ^ 3 / 4) / 2 ^ 53 + 1 / 2 ^ 199)
    (hy : |y - (X + X ^ 2 / 2 + X ^ 3 / 2 * Q)| ≤ a ^ 3 / 2 ^ 70)
    (hw1 : a ^ 3 * 2 / 2 ^ 53 * (1 - 1 / 2 ^ 50) + a * 4 / 2 ^ 106 * (1 - 1 / 2 ^ 50) - 1 / 2 ^ 195 ≤ w) :
    |S + l - y| ≤ a ^ 3 * (3 / 2) / 2 ^ 53 + a * (3 / 2) / 2 ^ 106 + 1 / 2 ^ 190 ∧
      a ^ 3 * (3 / 2) / 2 ^ 53 + a * (3 / 2) / 2 ^ 106 + 1 / 2 ^ 190 + (|l| + w) / 2 ^ 53 +
        1 / 2 ^ 200 ≤ w ∧ |l| ≤ 1 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have h2 : a ^ 2 ≤ a / 16 := by nlinarith only [ha, ha1]
  have h3 : a ^ 3 ≤ a ^ 2 / 16 := by nlinarith only [ha, ha1, sq_nonneg a]
  have h30 : 0 ≤ a ^ 3 := by positivity
  have hX2 : X ^ 2 = a ^ 2 := by rw [← hXa, sq_abs]
  have hX3 : |X ^ 3| = a ^ 3 := by rw [abs_pow, hXa]
  have hq1 : |q| ≤ 16 / 45 + 3 / 2 ^ 55 := by have := abs_le_of_sub hq; linarith only [this, hQ]
  -- `n - x³Q/2`, four parts
  have k1 : |(M - X * P) * q| ≤ (a ^ 3 * (33 / 64) / 2 ^ 53 + 1 / 2 ^ 200) * (16 / 45 + 3 / 2 ^ 55) :=
    pm hM hq1
  have k2 : |X * (P - X ^ 2 / 2) * q| ≤ a * (a ^ 2 / 2 ^ 54 + 1 / 2 ^ 200) * (16 / 45 + 3 / 2 ^ 55) := by
    have := pm (pm (le_of_eq hXa) hP) hq1; rw [abs_mul] at this ⊢; exact this
  have k3 : |X ^ 3 / 2 * (q - Q)| ≤ a ^ 3 / 2 * (3 / 2 ^ 55) := by
    rw [abs_mul, abs_div, hX3, abs_two]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hd : n - X ^ 3 / 2 * Q = (n - M * q) + (M - X * P) * q + X * (P - X ^ 2 / 2) * q +
      X ^ 3 / 2 * (q - Q) := by ring
  have kn : |n - X ^ 3 / 2 * Q| ≤ a ^ 3 * (1 / 5) / 2 ^ 53 + 1 / 2 ^ 200 +
      (a ^ 3 * (33 / 64) / 2 ^ 53 + 1 / 2 ^ 200) * (16 / 45 + 3 / 2 ^ 55) +
      a * (a ^ 2 / 2 ^ 54 + 1 / 2 ^ 200) * (16 / 45 + 3 / 2 ^ 55) + a ^ 3 / 2 * (3 / 2 ^ 55) := by
    rw [hd]; exact (abs_add4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add hn k1) k2) k3)
  -- `s + l - y`
  have hd2 : S + l - y = (l - (E + t)) + (t - (L + n)) + (n - X ^ 3 / 2 * Q) -
      (y - (X + X ^ 2 / 2 + X ^ 3 / 2 * Q)) := by rw [hL, hE]; ring
  have hsum : |S + l - y| ≤ a ^ 3 * (3 / 2) / 2 ^ 53 + a * (3 / 2) / 2 ^ 106 + 1 / 2 ^ 190 := by
    rw [hd2]
    have := abs_sub (l - (E + t) + (t - (L + n)) + (n - X ^ 3 / 2 * Q)) (y - (X + X ^ 2 / 2 + X ^ 3 / 2 * Q))
    have := abs_add_three (l - (E + t)) (t - (L + n)) (n - X ^ 3 / 2 * Q)
    have hm : a * (1 / 2 ^ 200) ≤ 1 / 2 ^ 204 := by nlinarith only [ha, ha1]
    nlinarith only [this, ‹|l - (E + t) + (t - (L + n)) + (n - X ^ 3 / 2 * Q) -
      (y - (X + X ^ 2 / 2 + X ^ 3 / 2 * Q))| ≤ _›, hl, ht, kn, hy, h2, h3, h30, ha, hm]
  have hlb : |l| ≤ a * (17 / 16) / 2 ^ 53 * (1 + 1 / 2 ^ 52) + (a ^ 2 / 2 ^ 54 + a ^ 3 / 4) * (1 + 1 / 2 ^ 52) +
      1 / 2 ^ 198 := by
    have r1 := abs_le_of_sub hl
    have r2 := abs_add_le E t
    have h30' : 0 ≤ a ^ 2 := sq_nonneg a
    linarith only [r1, r2, hEb, htb, ha, h30, h30']
  refine ⟨hsum, ?_, by linarith only [hlb, ha1, h2, h3, h30]⟩
  nlinarith only [hlb, hw1, h2, h3, h30, ha, ha0]

end Mathri.Expm1
