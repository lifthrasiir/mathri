/-
The error of the product by `log 2` in the binary64 `log` (`Mathri.Log.F64.Fn`), on real numbers.

The kernel of `log2` gives `h + l` within `37·2^-69·|y|` of `y = log2 x`, with `|l| ≤ 2^-12·|y|`.
With `rh = RN(h·LH)`, `e1 = h·LH - rh` (exact) and `t = RN(h·LL + e1)`:

* `ln_sumG`: for a kernel within `K·|y|` with `|l| ≤ Lr·|y|`, `rh + l·LH + t` is within
  `(K + 1.45·Lr·2^-55 + 2^-100)·|ℓ|` of `ℓ = y·log 2`.
* `ln_sum`: `rh + l·LH + t` is within `43·2^-69·|ℓ|` of `ℓ = y·log 2`: `37` from the kernel, `6` from
  `l·(LH - log 2)`, the rest below `2^-100`; `|l·LH| ≤ 1.01·2^-12·|ℓ|` and `|t| ≤ 2^-50·|ℓ|`.
* `ln_ziv_real`: with `e = RN(rh·2^-63)`, `d∓ = RN(l·LH + RN(t ∓ e))` brackets `ℓ - rh`: the one
  rounding of `l·LH + …` costs at most `16.2·2^-69·|ℓ|`, and `43 + 16.2 < 63.9 ≤ e/|ℓ|·2^69`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log

set_option exponentiation.threshold 2000

/-- **The sum** `rh + l·LH + t` against `ℓ = y·Λ`, for a kernel within `K·|y|` whose `|l|` is at
most `Lr·|y|`. -/
theorem ln_sumG {Λ y H Lw LH LL rh e1 t E K Lr : ℝ} (hΛ1 : 6931 / 10000 < Λ)
    (hK : K ≤ 1 / 2 ^ 50) (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ 1 / 64)
    (hk : |H + Lw - y| ≤ K * |y|) (hl : |Lw| ≤ Lr * |y|)
    (hL : |LH + LL - Λ| ≤ 1 / 2 ^ 108) (hLL : |LL| ≤ 1 / 2 ^ 55) (hLH : |LH| ≤ 7 / 10)
    (he : rh + e1 = H * LH) (hrh : |rh - H * LH| ≤ 1 / 2 ^ 53 * |H * LH| + E)
    (ht : |t - (H * LL + e1)| ≤ 1 / 2 ^ 53 * |H * LL + e1| + E)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hE : 0 ≤ E) (hE' : E ≤ 1 / 2 ^ 1000) :
    |rh + Lw * LH + t - y * Λ| ≤ (K + 145 / 100 * Lr / 2 ^ 55 + 1 / 2 ^ 100) * |y * Λ| ∧
      |Lw * LH| ≤ 101 / 100 * Lr * |y * Λ| ∧ |t| ≤ 1 / 2 ^ 50 * |y * Λ| := by
  set Y := |y| with hYd
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hyΛ : |y * Λ| = Y * Λ := by rw [abs_mul, abs_of_pos hΛ0]
  rw [hyΛ]
  have hY0 : 0 ≤ Y := abs_nonneg y
  have hKY : K * Y ≤ 1 / 2 ^ 50 * Y := mul_le_mul_of_nonneg_right hK hY0
  have hLY : Lr * Y ≤ 1 / 64 * Y := mul_le_mul_of_nonneg_right hLr hY0
  have hLY0 : 0 ≤ Lr * Y := mul_nonneg hLr0 hY0
  -- `|H| ≤ 2·|y|`
  have hH : |H| ≤ 2 * Y := by
    have := abs_sub (H + Lw - y) (Lw - y)
    rw [show H + Lw - y - (Lw - y) = H by ring] at this
    have h2 := abs_sub Lw y
    linarith only [this, h2, hk, hl, hY0, hYd, hKY, hLY]
  have hHLH : |H * LH| ≤ 14 / 10 * Y := by
    rw [abs_mul]; nlinarith only [hH, hLH, abs_nonneg H, abs_nonneg LH, hY0]
  have hHLL : |H * LL| ≤ 2 / 2 ^ 55 * Y := by
    rw [abs_mul]; nlinarith only [hH, hLL, abs_nonneg H, abs_nonneg LL, hY0]
  have he1 : |e1| ≤ 14 / 10 / 2 ^ 53 * Y + E := by
    rw [show e1 = -(rh - H * LH) by linarith only [he], abs_neg]; linarith only [hrh, hHLH]
  have hin : |H * LL + e1| ≤ 2 / 2 ^ 55 * Y + (14 / 10 / 2 ^ 53 * Y + E) :=
    (abs_add_le _ _).trans (add_le_add hHLL he1)
  have hεt : |t - (H * LL + e1)| ≤ 1 / 2 ^ 104 * Y + 2 * E := by
    have : 1 / 2 ^ 53 * |H * LL + e1| ≤ 1 / 2 ^ 53 * (2 / 2 ^ 55 * Y + (14 / 10 / 2 ^ 53 * Y + E)) :=
      mul_le_mul_of_nonneg_left hin (by norm_num)
    linarith only [ht, this, hY0, hE]
  -- the pieces
  have hLHΛ : |LH - Λ| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 108 := by
    have := abs_sub (LH + LL - Λ) LL
    rw [show LH + LL - Λ - LL = LH - Λ by ring] at this; linarith only [this, hL, hLL]
  have p1 : |(H + Lw - y) * Λ| ≤ K * Y * Λ := by
    rw [abs_mul, abs_of_pos hΛ0]; exact mul_le_mul_of_nonneg_right hk hΛ0.le
  have p2 : |H * (LH + LL - Λ)| ≤ 2 * Y * (1 / 2 ^ 108) := by
    rw [abs_mul]; exact mul_le_mul hH hL (abs_nonneg _) (by positivity)
  have p3 : |Lw * (LH - Λ)| ≤ Lr * Y * (1 / 2 ^ 55 + 1 / 2 ^ 108) := by
    rw [abs_mul]; exact mul_le_mul hl hLHΛ (abs_nonneg _) (by positivity)
  have e : rh + Lw * LH + t - y * Λ = (H + Lw - y) * Λ + H * (LH + LL - Λ) + Lw * (LH - Λ) +
      (t - (H * LL + e1)) := by linear_combination he
  -- `Y ≤ 1.443·Y·Λ`, and `E` is far below `Y·Λ`
  have hYΛ : 6931 / 10000 * Y ≤ Y * Λ := by nlinarith only [hΛ1, hY0]
  have hLYΛ : Lr * (6931 / 10000 * Y) ≤ Lr * (Y * Λ) := mul_le_mul_of_nonneg_left hYΛ hLr0
  have hEY : E ≤ 1 / 2 ^ 120 * (Y * Λ) := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 * (6931 / 10000 * (1 / 2 ^ 54)) := by norm_num
    nlinarith only [this, hE', hYΛ, hy]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_add_three ((H + Lw - y) * Λ) (H * (LH + LL - Λ)) (Lw * (LH - Λ))
    have : K * Y * Λ = K * (Y * Λ) := by ring
    linarith only [h3, p1, p2, p3, hεt, this, hYΛ, hEY, hY0, hLYΛ, hLY0]
  · rw [abs_mul]
    have : |Lw| * |LH| ≤ Lr * Y * (7 / 10) :=
      mul_le_mul hl hLH (abs_nonneg _) (by positivity)
    linarith only [this, hLYΛ, hLY0]
  · have := abs_sub_abs_le_abs_sub t (H * LL + e1)
    linarith only [this, hεt, hin, hYΛ, hEY, hY0]

/-- **The sum** for the kernel of `cr` (`37·2^-69`, `2^-12`). -/
private theorem ln_sum {Λ y H Lw LH LL rh e1 t E : ℝ} (hΛ1 : 6931 / 10000 < Λ)
    (hk : |H + Lw - y| ≤ 37 / 2 ^ 69 * |y|) (hl : |Lw| ≤ 1 / 2 ^ 12 * |y|)
    (hL : |LH + LL - Λ| ≤ 1 / 2 ^ 108) (hLL : |LL| ≤ 1 / 2 ^ 55) (hLH : |LH| ≤ 7 / 10)
    (he : rh + e1 = H * LH) (hrh : |rh - H * LH| ≤ 1 / 2 ^ 53 * |H * LH| + E)
    (ht : |t - (H * LL + e1)| ≤ 1 / 2 ^ 53 * |H * LL + e1| + E)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hE : 0 ≤ E) (hE' : E ≤ 1 / 2 ^ 1000) :
    |rh + Lw * LH + t - y * Λ| ≤ 43 / 2 ^ 69 * |y * Λ| ∧
      |Lw * LH| ≤ 101 / 100 / 2 ^ 12 * |y * Λ| ∧ |t| ≤ 1 / 2 ^ 50 * |y * Λ| := by
  obtain ⟨r1, r2, r3⟩ := ln_sumG hΛ1 (by norm_num) (by norm_num) (by norm_num) hk hl hL
    hLL hLH he hrh ht hy hE hE'
  have h0 := abs_nonneg (y * Λ)
  refine ⟨r1.trans (mul_le_mul_of_nonneg_right (by norm_num) h0), ?_, r3⟩
  exact r2.trans_eq (by ring)

/-- **Ziv's test on real numbers**: `rh + d₋ ≤ ℓ ≤ rh + d₊` for `rh > 0`, the reverse for
`rh < 0`, where `d∓ = RN(A + RN(t ∓ e))` and `e = RN(rh·2^-63)`. -/
theorem ln_ziv_real {ℓ rh A t e m1 d1 m2 d2 E : ℝ}
    (hS : |rh + A + t - ℓ| ≤ 43 / 2 ^ 69 * |ℓ|) (hA : |A| ≤ 101 / 100 / 2 ^ 12 * |ℓ|)
    (ht : |t| ≤ 1 / 2 ^ 50 * |ℓ|) (hℓ : 1 / 2 ^ 55 ≤ |ℓ|)
    (he : |e - rh * (1 / 2 ^ 63)| ≤ 1 / 2 ^ 53 * |rh * (1 / 2 ^ 63)| + E)
    (hm1 : |m1 - (t - e)| ≤ 1 / 2 ^ 53 * |t - e| + E) (hd1 : |d1 - (A + m1)| ≤ 1 / 2 ^ 53 * |A + m1| + E)
    (hm2 : |m2 - (t + e)| ≤ 1 / 2 ^ 53 * |t + e| + E) (hd2 : |d2 - (A + m2)| ≤ 1 / 2 ^ 53 * |A + m2| + E)
    (hE' : E ≤ 1 / 2 ^ 1000) :
    (0 < rh → rh + d1 ≤ ℓ ∧ ℓ ≤ rh + d2) ∧ (rh < 0 → rh + d2 ≤ ℓ ∧ ℓ ≤ rh + d1) ∧
      (0 < rh ↔ 0 < ℓ) ∧ rh ≠ 0 := by
  set Q := |ℓ| with hQd
  have hQ0 : 0 ≤ Q := abs_nonneg ℓ
  have hEQ : E ≤ 1 / 2 ^ 900 * Q := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 55) := by norm_num
    nlinarith only [this, hE', hℓ]
  -- `rh` against `ℓ`
  have hrl : |rh - ℓ| ≤ 1 / 2 ^ 11 * Q := by
    have h1 := abs_sub (rh + A + t - ℓ) (A + t)
    rw [show rh + A + t - ℓ - (A + t) = rh - ℓ by ring] at h1
    have h2 := abs_add_le A t
    linarith only [h1, h2, hS, hA, ht, hQ0]
  have hrh : |rh| ≤ 2 * Q := by
    have := abs_sub_abs_le_abs_sub rh ℓ; linarith only [this, hrl, hQ0]
  have hrh' : Q - 1 / 2 ^ 11 * Q ≤ |rh| := by
    have := abs_sub_abs_le_abs_sub ℓ rh; rw [abs_sub_comm] at this; linarith only [this, hrl]
  -- `e`
  have he' : |e - rh * (1 / 2 ^ 63)| ≤ 2 / 2 ^ 116 * Q + E := by
    have : |rh * (1 / 2 ^ 63)| = |rh| * (1 / 2 ^ 63) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63)]
    rw [this] at he; linarith only [he, hrh]
  have hea : |e| ≤ 3 / 2 ^ 63 * Q := by
    have h1 := abs_sub_abs_le_abs_sub e (rh * (1 / 2 ^ 63))
    have : |rh * (1 / 2 ^ 63)| = |rh| * (1 / 2 ^ 63) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63)]
    linarith only [h1, this, hrh, he', hEQ, hQ0]
  -- the roundings
  have bm1 : |m1 - (t - e)| ≤ 1 / 2 ^ 100 * Q := by
    have := abs_sub t e; have : 1 / 2 ^ 53 * |t - e| ≤ 1 / 2 ^ 53 * (|t| + |e|) :=
      mul_le_mul_of_nonneg_left this (by norm_num)
    linarith only [hm1, this, ht, hea, hEQ, hQ0]
  have bm2 : |m2 - (t + e)| ≤ 1 / 2 ^ 100 * Q := by
    have := abs_add_le t e; have : 1 / 2 ^ 53 * |t + e| ≤ 1 / 2 ^ 53 * (|t| + |e|) :=
      mul_le_mul_of_nonneg_left this (by norm_num)
    linarith only [hm2, this, ht, hea, hEQ, hQ0]
  have bA1 : |A + m1| ≤ 102 / 100 / 2 ^ 12 * Q := by
    have h1 := abs_add_le A m1
    have h2 : |m1| ≤ |t| + |e| + 1 / 2 ^ 100 * Q := by
      have k1 := abs_sub_abs_le_abs_sub m1 (t - e); have k2 := abs_sub t e
      linarith only [k1, k2, bm1]
    linarith only [h1, h2, hA, ht, hea, hQ0]
  have bA2 : |A + m2| ≤ 102 / 100 / 2 ^ 12 * Q := by
    have h1 := abs_add_le A m2
    have h2 : |m2| ≤ |t| + |e| + 1 / 2 ^ 100 * Q := by
      have k1 := abs_sub_abs_le_abs_sub m2 (t + e); have k2 := abs_add_le t e
      linarith only [k1, k2, bm2]
    linarith only [h1, h2, hA, ht, hea, hQ0]
  have bd1 : |d1 - (A + m1)| ≤ 1663 / 100 / 2 ^ 69 * Q := by
    have : 1 / 2 ^ 53 * |A + m1| ≤ 1 / 2 ^ 53 * (102 / 100 / 2 ^ 12 * Q) :=
      mul_le_mul_of_nonneg_left bA1 (by norm_num)
    linarith only [hd1, this, hEQ, hQ0]
  have bd2 : |d2 - (A + m2)| ≤ 1663 / 100 / 2 ^ 69 * Q := by
    have : 1 / 2 ^ 53 * |A + m2| ≤ 1 / 2 ^ 53 * (102 / 100 / 2 ^ 12 * Q) :=
      mul_le_mul_of_nonneg_left bA2 (by norm_num)
    linarith only [hd2, this, hEQ, hQ0]
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  obtain ⟨m11, m12⟩ := abs_le.1 bm1
  obtain ⟨m21, m22⟩ := abs_le.1 bm2
  obtain ⟨d11, d12⟩ := abs_le.1 bd1
  obtain ⟨d21, d22⟩ := abs_le.1 bd2
  obtain ⟨e1, e2⟩ := abs_le.1 he'
  obtain ⟨r1, r2⟩ := abs_le.1 hrl
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num) hℓ
  rcases lt_or_gt_of_ne (show rh ≠ 0 by intro h; rw [h, abs_zero] at hrh'; linarith only [hrh', hQ])
    with hn | hp
  · -- `rh < 0`, `ℓ < 0`
    have hl : ℓ < 0 := by
      by_contra hc; push Not at hc
      have : Q = ℓ := by rw [hQd, abs_of_nonneg hc]
      linarith only [r1, hn, hQ, this]
    have hQv : Q = -ℓ := by rw [hQd, abs_of_neg hl]
    refine ⟨fun h => absurd h (not_lt.2 hn.le), fun _ => ⟨?_, ?_⟩, ⟨fun h => absurd h (not_lt.2 hn.le),
      fun h => absurd h (not_lt.2 hl.le)⟩, hn.ne⟩
    · linarith only [s1, s2, m21, m22, d21, d22, e1, e2, r1, r2, hEQ, hl, hQv]
    · linarith only [s1, s2, m11, m12, d11, d12, e1, e2, r1, r2, hEQ, hl, hQv]
  · have hl : 0 < ℓ := by
      by_contra hc; push Not at hc
      have : Q = -ℓ := by rw [hQd, abs_of_nonpos hc]
      linarith only [r2, hp, hQ, this]
    have hQv : Q = ℓ := by rw [hQd, abs_of_pos hl]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h (not_lt.2 hp.le), ⟨fun _ => hl, fun _ => hp⟩,
      hp.ne'⟩
    · linarith only [s1, s2, m11, m12, d11, d12, e1, e2, r1, r2, hEQ, hl, hQv]
    · linarith only [s1, s2, m21, m22, d21, d22, e1, e2, r1, r2, hEQ, hl, hQv]

end Mathri.Log
