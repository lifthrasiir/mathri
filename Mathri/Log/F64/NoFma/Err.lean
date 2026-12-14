/-
The product by `log 2` without FMA of the binary64 `log` (`log_p0`'s in `Mathri.Log.F64.P0.NoFma`,
`log_cr`'s in `Mathri.Log.F64.CR.NoFma`). `c = hi(LH, 30)` has 23 bits (`wLnHa`), so `h1·c` and
`(h - h1)·c` are exact for `h1 = hi(h, 27)` (`Mathri.Log2.l64n_th`), and `cr = RN((LH - c) + LL)`
(`wLnHb`) carries the rest of `log 2` (`lnSplit_spec`). On real numbers:

    rh + e1 = h·c                exact
    m = RN(h·cr),  t = RN(m + e1),  n = RN(l·LH),  d = RN(n + t)

`ln_sumN`: `rh + d` is within `(K + Lr/2^51 + 2^-65)·|y·log 2|` of `y·log 2`, for `h + l` within
`K·|y|` of `y` and `|l| ≤ Lr·|y|`.
-/
module

public import Mathri.Log2.F64.Err
public import Mathri.Log.F64.Fn
import Mathri.Sin.F64.CR.FastKernel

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

/-- `c = hi(LH, 30) = 5814539·2^-23`. -/
def wLnHa : Nat := 0x3fe62e42c0000000
/-- `cr = RN((LH - c) + LL) = 4431643822349903·2^-75`. -/
def wLnHb : Nat := 0x3e7f7d1cf79abc9e

open Mathri.F64 FloatLib.Floats in
set_option maxRecDepth 8000 in
/-- **The split of `log 2`**: `c` with 23 bits, `c + cr` within `2^-70` of `LH + LL`. -/
theorem lnSplit_spec : Fin64 (d64 wLnHa) ∧ Fin64 (d64 wLnHb) ∧
    val (d64 wLnHa) = (5814539 : ℤ) * 2 ^ (-23 : ℤ) ∧ 1 / 2 ≤ val (d64 wLnHa) ∧
    val (d64 wLnHa) ≤ 1443 / 1000 ∧
    |val (d64 wLnHb) - (val (d64 wLnH) - val (d64 wLnHa) + val (d64 wLnL))| ≤ 1 / 2 ^ 70 ∧
    |val (d64 wLnHb)| ≤ 1 / 2 ^ 20 := by
  obtain ⟨fa, va⟩ := F64.of_decodes (w := wLnHa) (q := 5814539 / 2 ^ 23) (by decide +kernel)
  obtain ⟨fb, vb⟩ := F64.of_decodes (w := wLnHb) (q := 4431643822349903 / 2 ^ 75)
    (by decide +kernel)
  obtain ⟨-, vH⟩ := F64.of_decodes (w := wLnH) (q := 6243314768165359 / 2 ^ 53) (by decide +kernel)
  obtain ⟨-, vL⟩ := F64.of_decodes (w := wLnL) (q := 7525737178955839 / 2 ^ 108)
    (by decide +kernel)
  push_cast at va vb vH vL
  refine ⟨fa, fb, by rw [va]; norm_num, by rw [va]; norm_num, by rw [va]; norm_num, ?_, ?_⟩
  · rw [vb, show d64 wLnH = ExecFloat.Binary.ofNatBits wLnH from rfl,
      show d64 wLnL = ExecFloat.Binary.ofNatBits wLnL from rfl, vH, va, vL]
    rw [abs_le]; constructor <;> norm_num
  · rw [vb, abs_of_pos (by norm_num)]; norm_num

end Mathri.Log
