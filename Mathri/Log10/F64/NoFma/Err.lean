/-
The product by `log10 2` without FMA of the binary64 `log10` (`log10_p0`'s in
`Mathri.Log10.F64.P0.NoFma`, `log10_cr`'s in `Mathri.Log10.F64.CR.NoFma`), as `log`'s
(`Mathri.Log.F64.NoFma.Err`). `c = hi(LH, 30)` has 23 bits (`wLgHa`), in `[1/4, 1/2]`, so `h1·c` and
`(h - h1)·c` are exact for `h1 = hi(h, 27)` (`lg_th`, `Mathri.Log2.l64n_th` for that binade), and
`cr = RN((LH - c) + LL)` (`wLgHb`) carries the rest of `log10 2` (`lgSplit_spec`). On real numbers:

    rh + e1 = h·c                exact
    m = RN(h·cr),  t = RN(m + e1),  n = RN(l·LH),  d = RN(n + t)

`lg_sumN`: `rh + d` is within `(K + Lr/2^51 + 2^-65)·|y·log 2|` of `y·log 2`, for `h + l` within
`K·|y|` of `y` and `|l| ≤ Lr·|y|`.
-/
module

public import Mathri.Log2.F64.Err
public import Mathri.Log10.F64.Fn
import Mathri.Sin.F64.CR.FastKernel
public import Mathri.Log2.F64.P0.NoFma.Kernel
import Mathri.F64.Split
import Mathri.Log2.F64.P1.Kernel

@[expose] public section

namespace Mathri.Log10

open Mathri.Log2 Mathri.Sin
open Mathri.F64 (pm abs_add4)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The product by `log10 2` without FMA** (`Mathri.Log.ln_sumN` for `log10 2`). -/
theorem lg_sumN {Λ y H Lw LH LL c cr rh e1 m t n d K Lr : ℝ} (hΛ1 : 30102 / 100000 < Λ)
    (hK : K ≤ 1 / 2 ^ 50) (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ 1 / 64)
    (hk : |H + Lw - y| ≤ K * |y|) (hl : |Lw| ≤ Lr * |y|)
    (hL : |LH + LL - Λ| ≤ 1 / 2 ^ 108) (hLL : |LL| ≤ 1 / 2 ^ 55) (hLH : |LH| ≤ 31 / 100)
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
  have hYΛ : 30102 / 100000 * Y ≤ Y * Λ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hΛ1.le hY0
  have hLYΛ : 30102 / 100000 * (Lr * Y) ≤ Lr * Y * Λ := by
    rw [mul_comm (30102 / 100000 : ℝ)]; exact mul_le_mul_of_nonneg_left hΛ1.le hLY0
  have hη : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 146 * Y := by
    have := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 146)
    linarith only [this]
  have hR : (K + Lr / 2 ^ 51 + 1 / 2 ^ 65) * (Y * Λ) = K * Y * Λ + (Lr * Y * Λ) / 2 ^ 51 +
      (Y * Λ) / 2 ^ 65 := by ring
  rw [hR]
  linarith only [s1, s2, s3, ed', en', et', em', bm, bn, bt, p1, p2, p3, p4, hYΛ, hLYΛ, hη, hY0,
    hLY0, hLY]

open Mathri.F64 Mathri.NoFma Mathri.Log2 FloatLib.Floats in
set_option maxRecDepth 8000 in
/-- **The split product by `c`** (`Mathri.Log2.l64n_th` for `c` in `[1/4, 1/2]`): `c` of 23 bits,
`wh` zero or at least `2^-81`: `hi(wh, 27)·c` and `(wh - hi(wh, 27))·c` are exact. -/
theorem lg_th {wh c : Binary64} (fwh : Fin64 wh) (fc : Fin64 c)
    (hwh0 : val wh = 0 ∨ 1 / 2 ^ 81 ≤ |val wh|) (hwh1 : |val wh| ≤ 2048)
    {M e : ℤ} (hcM : val c = M * 2 ^ e) (hM : |M| < 2 ^ 23) (hc1 : 1 / 4 ≤ val c)
    (hc2 : val c ≤ 1 / 2) :
    Fin64 (hi wh 27 * c) ∧ Fin64 ((wh - hi wh 27) * c) ∧
      val (hi wh 27 * c) + val ((wh - hi wh 27) * c) = val wh * val c ∧
      |val (hi wh 27 * c)| ≤ 1 / 2 * |val wh| ∧
      |val ((wh - hi wh 27) * c)| ≤ 1 / 2 ^ 24 * |val wh| ∧
      (val (hi wh 27 * c) = 0 ∨ 1 / 2 ^ 85 ≤ |val (hi wh 27 * c)|) := by
  have nrm : val wh = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val wh| :=
    hwh0.imp_right (fun h => le_trans (by norm_num) h)
  obtain ⟨fw1, ⟨M1, e1, hM1e, hM1, -⟩, gw, hwl, hw1⟩ := hi_spec fwh nrm 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hwl
  set w1 := hi wh 27
  have hca : |val c| = val c := abs_of_pos (by linarith only [hc1])
  have fd : Fin64 (wh - w1) := sub_fin fwh fw1 (big4096 (by linarith only [hwl, hwh1]))
  have vd : val (wh - w1) = val wh - val w1 := sub_exact fd gw
  have f1 : Fin64 (w1 * c) := mul_fin fw1 fc (big4096 (by
    rw [abs_mul, hca]
    have := mul_le_mul hw1 hc2 (by linarith only [hc1]) (abs_nonneg _)
    linarith only [this, hwh1]))
  have f2 : Fin64 ((wh - w1) * c) := mul_fin fd fc (big4096 (by
    rw [abs_mul, hca, vd]
    have := mul_le_mul hwl hc2 (by linarith only [hc1]) (by positivity)
    linarith only [this, hwh1]))
  have b1 : |val w1 * val c| ≤ 1 / 2 * |val wh| := by
    rw [abs_mul, hca]
    have := mul_le_mul hw1 hc2 (by linarith only [hc1]) (abs_nonneg _)
    linarith only [this]
  have b2 : |(val wh - val w1) * val c| ≤ 1 / 2 ^ 26 * |val wh| := by
    rw [abs_mul, hca]
    have := mul_le_mul hwl hc2 (by linarith only [hc1]) (by positivity)
    linarith only [this, abs_nonneg (val wh)]
  rcases hwh0 with h0 | h0
  · -- `wh = 0`
    have v1 : val w1 = 0 := abs_nonpos_iff.1 (by rw [h0, abs_zero] at hw1; exact hw1)
    have e1 : val (w1 * c) = 0 := by
      rw [mul_exact f1 (by rw [v1, zero_mul]; exact onGrid_zero), v1, zero_mul]
    have e2 : val ((wh - w1) * c) = 0 := by
      rw [mul_exact f2 (by rw [vd, h0, v1, sub_zero, zero_mul]; exact onGrid_zero), vd, h0, v1,
        sub_zero, zero_mul]
    refine ⟨f1, f2, by rw [e1, e2, h0]; ring, by rw [e1, abs_zero]; positivity,
      by rw [e2, abs_zero]; positivity, Or.inl e1⟩
  -- the binade of `wh`
  have hne : val wh ≠ 0 := by
    intro h; rw [h, abs_zero] at h0; norm_num at h0
  obtain ⟨E, hE1, hE2⟩ := exists_binade hne
  have hEl : -82 ≤ E := by
    have : (2 : ℝ) ^ (-81 : ℤ) < 2 ^ (E + 1) :=
      (le_trans (by norm_num) h0).trans_lt hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  obtain ⟨nw, hnw⟩ := exists_int_of_le (onGrid_val fwh) E hE1
  have mwh : IsMul (E - 52) (val wh) := ⟨nw, hnw⟩
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) E
  have hE2' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hw1l : (2 : ℝ) ^ (E - 1) ≤ |val w1| := by
    have h1 := abs_sub_abs_le_abs_sub (val wh) (val w1)
    have : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
    rw [this]
    have h2 : 1 / 2 ^ 25 * |val wh| ≤ 1 / 2 * |val wh| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h1, hwl, h2, hE1]
  have mw1 : IsMul (E - 26) (val w1) :=
    isMul_split hM1e (n := 26) (by simpa using hM1) hw1l (by push_cast; omega)
  have mc : IsMul (-24) (val c) :=
    isMul_split hcM (n := 23) (by simpa using hM) (E := -2)
      (by rw [hca, show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; exact hc1) (by norm_num)
  -- `th`, exact
  have bw1c : |val w1 * val c| ≤ 2 ^ (E + 2) := by
    have : (2 : ℝ) ^ (E + 2) = 4 * 2 ^ E := by
      rw [zpow_add₀ (by norm_num)]; norm_num; ring
    rw [this]; linarith only [b1, hE2, hE2', hp, abs_nonneg (val wh)]
  have v1 : val (w1 * c) = val w1 * val c :=
    mul_exact f1 (onGrid_isMul (K := E - 50) (by omega) ((mw1.mul mc).mono (by omega)) bw1c
      (zpow_lt_zpow_right₀ (by norm_num) (by omega)))
  -- `t1`, exact
  have md : IsMul (E - 52) (val wh - val w1) := mwh.sub (mw1.mono (by omega))
  have bdc : |(val wh - val w1) * val c| ≤ 2 ^ (E - 24) := by
    have : (2 : ℝ) ^ (E - 24) = 2 ^ E / 2 ^ 24 := by
      rw [zpow_sub₀ (by norm_num)]; norm_num
    rw [this]; linarith only [b2, hE2, hE2', hp]
  have v2 : val ((wh - w1) * c) = (val wh - val w1) * val c := by
    rw [mul_exact f2 (by
      rw [vd]
      exact onGrid_isMul (K := E - 76) (by omega) ((md.mul mc).mono (by omega)) bdc
        (zpow_lt_zpow_right₀ (by norm_num) (by omega))), vd]
  refine ⟨f1, f2, by rw [v1, v2]; ring, by rw [v1]; exact b1,
    by rw [v2]; exact b2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), Or.inr ?_⟩
  rw [v1, abs_mul, hca]
  have h3 : (1 : ℝ) / 2 ^ 85 ≤ 2 ^ (E - 1) * (1 / 4) := by
    rw [show (1 : ℝ) / 2 ^ 85 = 2 ^ (-83 : ℤ) * (1 / 4) by norm_num]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
  have := mul_le_mul hw1l hc1 (by norm_num) (abs_nonneg _)
  linarith only [this, h3]

/-- `c = hi(LH, 30) = 5050445·2^-24`. -/
def wLgHa : Nat := 0x3fd3441340000000
/-- `cr = RN((LH - c) + LL) = 4678945944572401·2^-78`. -/
def wLgHb : Nat := 0x3e509f79fef311f1

open Mathri.F64 FloatLib.Floats in
set_option maxRecDepth 8000 in
/-- **The split of `log10 2`**: `c` with 23 bits, `c + cr` within `2^-70` of `LH + LL`. -/
theorem lgSplit_spec : Fin64 (d64 wLgHa) ∧ Fin64 (d64 wLgHb) ∧
    val (d64 wLgHa) = (5050445 : ℤ) * 2 ^ (-24 : ℤ) ∧ 1 / 4 ≤ val (d64 wLgHa) ∧
    val (d64 wLgHa) ≤ 1 / 2 ∧
    |val (d64 wLgHb) - (val (d64 wLgH) - val (d64 wLgHa) + val (d64 wLgL))| ≤ 1 / 2 ^ 70 ∧
    |val (d64 wLgHb)| ≤ 1 / 2 ^ 20 := by
  obtain ⟨fa, va⟩ := F64.of_decodes (w := wLgHa) (q := 5050445 / 2 ^ 24) (by decide +kernel)
  obtain ⟨fb, vb⟩ := F64.of_decodes (w := wLgHb) (q := 4678945944572401 / 2 ^ 78)
    (by decide +kernel)
  obtain ⟨-, vH⟩ := F64.of_decodes (w := wLgH) (q := 5422874305198591 / 2 ^ 54) (by decide +kernel)
  obtain ⟨-, vL⟩ := F64.of_decodes (w := wLgL) (q := -7278894375042337 / 2 ^ 111)
    (by decide +kernel)
  push_cast at va vb vH vL
  refine ⟨fa, fb, by rw [va]; norm_num, by rw [va]; norm_num, by rw [va]; norm_num, ?_, ?_⟩
  · rw [vb, show d64 wLgH = ExecFloat.Binary.ofNatBits wLgH from rfl,
      show d64 wLgL = ExecFloat.Binary.ofNatBits wLgL from rfl, vH, va, vL]
    rw [abs_le]; constructor <;> norm_num
  · rw [vb, abs_of_pos (by norm_num)]; norm_num

end Mathri.Log10
