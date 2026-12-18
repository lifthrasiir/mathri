/-
The error of the product by `log10 2` in the binary64 `log10` program of every rounding mode, on
real numbers: `Mathri.Log10.lg_sumG` with the roundings of `rh` and `t` within `2^-52`
(`lg_sumGM`).
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log10

set_option exponentiation.threshold 2000

/-- **The sum** `rh + l·LH + t` against `ℓ = y·Λ`, for a kernel within `K·|y|` whose `|l|` is at
most `Lr·|y|`. -/
theorem lg_sumGM {Λ y H Lw LH LL rh e1 t E K Lr : ℝ} (hΛ1 : 30102 / 100000 < Λ)
    (hK : K ≤ 1 / 2 ^ 50) (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ 1 / 64)
    (hk : |H + Lw - y| ≤ K * |y|) (hl : |Lw| ≤ Lr * |y|)
    (hL : |LH + LL - Λ| ≤ 1 / 2 ^ 108) (hLL : |LL| ≤ 1 / 2 ^ 55) (hLH : |LH| ≤ 31 / 100)
    (hLHΛ : |LH - Λ| ≤ 1 / 2 ^ 58)
    (he : rh + e1 = H * LH) (hrh : |rh - H * LH| ≤ 1 / 2 ^ 52 * |H * LH| + E)
    (ht : |t - (H * LL + e1)| ≤ 1 / 2 ^ 52 * |H * LL + e1| + E)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hE : 0 ≤ E) (hE' : E ≤ 1 / 2 ^ 1000) :
    |rh + Lw * LH + t - y * Λ| ≤ (K + 42 / 100 * Lr / 2 ^ 55 + 1 / 2 ^ 100) * |y * Λ| ∧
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
  have hHLH : |H * LH| ≤ 62 / 100 * Y := by
    rw [abs_mul]; nlinarith only [hH, hLH, abs_nonneg H, abs_nonneg LH, hY0]
  have hHLL : |H * LL| ≤ 2 / 2 ^ 55 * Y := by
    rw [abs_mul]; nlinarith only [hH, hLL, abs_nonneg H, abs_nonneg LL, hY0]
  have he1 : |e1| ≤ 62 / 100 / 2 ^ 52 * Y + E := by
    rw [show e1 = -(rh - H * LH) by linarith only [he], abs_neg]; linarith only [hrh, hHLH]
  have hin : |H * LL + e1| ≤ 2 / 2 ^ 55 * Y + (62 / 100 / 2 ^ 52 * Y + E) :=
    (abs_add_le _ _).trans (add_le_add hHLL he1)
  have hεt : |t - (H * LL + e1)| ≤ 1 / 2 ^ 103 * Y + 2 * E := by
    have : 1 / 2 ^ 52 * |H * LL + e1| ≤
        1 / 2 ^ 52 * (2 / 2 ^ 55 * Y + (62 / 100 / 2 ^ 52 * Y + E)) :=
      mul_le_mul_of_nonneg_left hin (by norm_num)
    linarith only [ht, this, hY0, hE]
  -- the pieces
  have p1 : |(H + Lw - y) * Λ| ≤ K * Y * Λ := by
    rw [abs_mul, abs_of_pos hΛ0]; exact mul_le_mul_of_nonneg_right hk hΛ0.le
  have p2 : |H * (LH + LL - Λ)| ≤ 2 * Y * (1 / 2 ^ 108) := by
    rw [abs_mul]; exact mul_le_mul hH hL (abs_nonneg _) (by positivity)
  have p3 : |Lw * (LH - Λ)| ≤ Lr * Y * (1 / 2 ^ 58) := by
    rw [abs_mul]; exact mul_le_mul hl hLHΛ (abs_nonneg _) (by positivity)
  have e : rh + Lw * LH + t - y * Λ = (H + Lw - y) * Λ + H * (LH + LL - Λ) + Lw * (LH - Λ) +
      (t - (H * LL + e1)) := by linear_combination he
  -- `Y ≤ 3.33·Y·Λ`, and `E` is far below `Y·Λ`
  have hYΛ : 30102 / 100000 * Y ≤ Y * Λ := by nlinarith only [hΛ1, hY0]
  have hLYΛ : Lr * (30102 / 100000 * Y) ≤ Lr * (Y * Λ) := mul_le_mul_of_nonneg_left hYΛ hLr0
  have hEY : E ≤ 1 / 2 ^ 120 * (Y * Λ) := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 * (30102 / 100000 * (1 / 2 ^ 54)) := by norm_num
    nlinarith only [this, hE', hYΛ, hy]
  have hLHb : LH ≤ Λ + 1 / 2 ^ 58 := by linarith only [(abs_le.1 hLHΛ).2]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_add_three ((H + Lw - y) * Λ) (H * (LH + LL - Λ)) (Lw * (LH - Λ))
    have : K * Y * Λ = K * (Y * Λ) := by ring
    linarith only [h3, p1, p2, p3, hεt, this, hYΛ, hEY, hY0, hLYΛ, hLY0]
  · rw [abs_mul]
    have hLH0 : |LH| ≤ Λ + 1 / 2 ^ 58 := by
      rcases abs_cases LH with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [h1]; exact hLHb
      · rw [h1]; linarith only [h2, hΛ1, (abs_le.1 hLHΛ).1]
    have h1 : |Lw| * |LH| ≤ Lr * Y * (Λ + 1 / 2 ^ 58) :=
      mul_le_mul hl hLH0 (abs_nonneg _) (by positivity)
    have h2 : Lr * Y * (Λ + 1 / 2 ^ 58) = Lr * (Y * Λ) + Lr * Y * (1 / 2 ^ 58) := by ring
    nlinarith only [h1, h2, hLYΛ, hLY0]
  · have := abs_sub_abs_le_abs_sub t (H * LL + e1)
    linarith only [this, hεt, hin, hYΛ, hEY, hY0]

end Mathri.Log10
