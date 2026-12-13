/-
The product by `log 2` of the FMA-free binary64 `log_p0` (`Mathri.Log.F64.P0.NoFma`), on real
numbers. With `c` the high part of `LH` and `cr ≈ LH - c + LL`:

    rh + e1 = h·c                exact
    m = RN(h·cr),  t = RN(m + e1),  n = RN(l·LH),  d = RN(n + t)

`ln_sumN`: `rh + d` is within `(K + Lr/2^51 + 2^-65)·|y·log 2|` of `y·log 2`, for `h + l` within
`K·|y|` of `y` and `|l| ≤ Lr·|y|`.
-/
module

public import Mathri.Log2.F64.Err
public import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log

open Mathri.Log2 Mathri.Sin
open Mathri.F64 (pm abs_add4)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The product by `log 2` without FMA.** -/
theorem ln_sumN {Λ y H Lw LH LL c cr rh e1 m t n d K Lr : ℝ} (hΛ1 : 6931 / 10000 < Λ)
    (hK : K ≤ 1 / 2 ^ 50) (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ 1 / 64)
    (hk : |H + Lw - y| ≤ K * |y|) (hl : |Lw| ≤ Lr * |y|)
    (hL : |LH + LL - Λ| ≤ 1 / 2 ^ 108) (hLL : |LL| ≤ 1 / 2 ^ 55) (hLH : |LH| ≤ 7 / 10)
    (hcr : |cr - (LH - c + LL)| ≤ 1 / 2 ^ 70) (hcrb : |cr| ≤ 1 / 2 ^ 20)
    (he : rh + e1 = H * c) (he1 : |e1| ≤ 1 / 2 ^ 24 * |H|)
    (em : RE m (H * cr)) (et : RE t (m + e1)) (en : RE n (Lw * LH)) (ed : RE d (n + t))
    (hy : 1 / 2 ^ 54 ≤ |y|) :
    |rh + d - y * Λ| ≤ (K + Lr / 2 ^ 51 + 1 / 2 ^ 65) * |y * Λ| := by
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
  -- the roundings
  obtain ⟨em', bm⟩ := fk_err em (pm hH hcrb)
  obtain ⟨et', bt⟩ := fk_err et (fk_abs_add bm (he1.trans (mul_le_mul_of_nonneg_left hH
    (by norm_num))))
  obtain ⟨en', bn⟩ := fk_err en (pm hl hLH)
  obtain ⟨ed', -⟩ := fk_err ed (fk_abs_add bn bt)
  -- the pieces
  have hLHΛ : |LH - Λ| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 108 := by
    have := abs_sub (LH + LL - Λ) LL
    rw [show LH + LL - Λ - LL = LH - Λ by ring] at this; linarith only [this, hL, hLL]
  have p1 : |(H + Lw - y) * Λ| ≤ K * Y * Λ := by
    rw [abs_mul, abs_of_pos hΛ0]; exact mul_le_mul_of_nonneg_right hk hΛ0.le
  have p2 := pm hH hL
  have p3 := pm hl hLHΛ
  have p4 := pm hH hcr
  have e : rh + d - y * Λ = ((d - (n + t)) + (n - Lw * LH) + (t - (m + e1)) + (m - H * cr)) +
      (H * (cr - (LH - c + LL)) + (H + Lw - y) * Λ + H * (LH + LL - Λ) + Lw * (LH - Λ)) := by
    linear_combination he
  rw [e]
  have s1 := abs_add4 (d - (n + t)) (n - Lw * LH) (t - (m + e1)) (m - H * cr)
  have s2 := abs_add4 (H * (cr - (LH - c + LL))) ((H + Lw - y) * Λ) (H * (LH + LL - Λ))
    (Lw * (LH - Λ))
  have s3 := abs_add_le ((d - (n + t)) + (n - Lw * LH) + (t - (m + e1)) + (m - H * cr))
    (H * (cr - (LH - c + LL)) + (H + Lw - y) * Λ + H * (LH + LL - Λ) + Lw * (LH - Λ))
  have hYΛ : 6931 / 10000 * Y ≤ Y * Λ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hΛ1.le hY0
  have hLYΛ : 6931 / 10000 * (Lr * Y) ≤ Lr * Y * Λ := by
    rw [mul_comm (6931 / 10000 : ℝ)]; exact mul_le_mul_of_nonneg_left hΛ1.le hLY0
  have hη : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 146 * Y := by
    have := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 146)
    linarith only [this]
  have hR : (K + Lr / 2 ^ 51 + 1 / 2 ^ 65) * (Y * Λ) = K * Y * Λ + (Lr * Y * Λ) / 2 ^ 51 +
      (Y * Λ) / 2 ^ 65 := by ring
  rw [hR]
  linarith only [s1, s2, s3, ed', en', et', em', bm, bn, bt, p1, p2, p3, p4, hYΛ, hLYΛ, hη, hY0,
    hLY0, hLY]

end Mathri.Log
