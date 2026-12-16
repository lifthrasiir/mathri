/-
The error of the FMA-free binary64 `log2_p26` and `log_p26` kernels
(`Mathri.Log2.F64.P26.NoFma.Fn`) on real numbers, with `u = 2^-53`: every rounding within `u·|v| + η`
of its argument `v`.

With `Y = log_b x = k·Lb + λ + log(1 + w*)/L` as in `Mathri.Log2.F64.PnErr`, the kernel computes,
each product rounded before its sum,

    w = RN(RN(z·R) - 1),  w2 = RN(w·w),  q ≈ Q(w),  s = RN(RN(k·C) + T),
    a = RN(RN(w·C0) + s),  m = RN(w2·q),  y = RN(m + a)

* `lrn_assemble`: `y - Y` from the error of each step;
* `lrn_one_real`, `lrn_far_real`, `lrn_k_real`: the three cases of `Mathri.Log2.F64.PnCore`, each
  within `2^12·u·|Y| + 1.51·φ·L·|Y| + 16η`. Off `1` the rounding of `z·R` costs up to `u`, against
  `|Y| ≥ 1/386`: about `1.7·10^3·u·|Y|`.
-/
module

public import Mathri.Log2.F64.PnErr

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The assembly**: `y` against `Y`, from the errors of each step. -/
theorem lrn_assemble {η L Y k C Lb T lam ws w s a w2 q Q C0 m y φ εC Es ET Ew Ea : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L)
    (hY : Y = k * Lb + lam + Real.log (1 + ws) / L)
    (hw : |w - ws| ≤ Ew) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 255)
    (hT : |T - lam| ≤ ET) (hs : |s - (k * C + T)| ≤ Es) (hC : |k * (C - Lb)| ≤ εC)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ Ea)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ (1 + 1 / 2 ^ 53) * (εC + ET + Es + Ea + φ * |w| + 3 / 2 * Ew +
      7 / 2 ^ 53 * (w * w) + 4 * η) + 1 / 2 ^ 53 * |Y| + η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hww0 : 0 ≤ w * w := mul_self_nonneg w
  rw [abs_of_nonneg hww0] at hw2
  -- `log(1 + w) - log(1 + w*)`
  have hl := log_one_add_sub hwW hwsW (by norm_num : (1 : ℝ) / 255 < 1)
  have hEw : |Real.log (1 + w) / L - Real.log (1 + ws) / L| ≤ 3 / 2 * Ew := by
    rw [← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have hEw0 : 0 ≤ Ew := (abs_nonneg _).trans hw
    have e : |w - ws| / (1 - 1 / 255) = 255 / 254 * |w - ws| := by ring
    have h1 : 255 / 254 * Ew ≤ 3 / 2 * Ew * L := by nlinarith only [hEw0, hL]
    linarith only [hl, e, hw, h1]
  -- `V = w·C0 + k·C + T + w²·Q` against `Y`
  have hV : |w * C0 + (k * C + T) + w * w * Q - Y| ≤ εC + ET + φ * |w| + 3 / 2 * Ew := by
    have e : w * C0 + (k * C + T) + w * w * Q - Y = k * (C - Lb) + (T - lam) +
        (w * (C0 + w * Q) - Real.log (1 + w) / L) +
        (Real.log (1 + w) / L - Real.log (1 + ws) / L) := by rw [hY]; ring
    rw [e]
    have a2 := abs_add_le (k * (C - Lb) + (T - lam) + (w * (C0 + w * Q) - Real.log (1 + w) / L))
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)
    have a3 := abs_add_le (k * (C - Lb) + (T - lam)) (w * (C0 + w * Q) - Real.log (1 + w) / L)
    have a4 := abs_add_le (k * (C - Lb)) (T - lam)
    linarith only [a2, a3, a4, hC, hT, hP, hEw]
  -- `m - w²·Q`
  have hqb : |q| ≤ 1 + 4 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  have hw2b : |w2| ≤ w * w + w * w / 2 ^ 53 + η := by
    have := abs_sub_abs_le_abs_sub w2 (w * w)
    rw [abs_of_nonneg hww0] at this; linarith only [this, hw2]
  have hw2q : |w2 * q| ≤ (w * w + w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul hw2b hqb (abs_nonneg _) (by positivity)
  have hE6 : |w2 * q - w * w * Q| ≤ (w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) + 4 / 2 ^ 53 * (w * w) := by
    have e : w2 * q - w * w * Q = (w2 - w * w) * q + w * w * (q - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hww0]
    have h1 : |w2 - w * w| * |q| ≤ (w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) :=
      mul_le_mul (by linarith only [hw2]) hqb (abs_nonneg _) (by positivity)
    have h2 : w * w * |q - Q| ≤ w * w * (4 / 2 ^ 53) := mul_le_mul_of_nonneg_left hq hww0
    linarith only [h1, h2]
  have hmQ : |m - w * w * Q| ≤ 7 / 2 ^ 53 * (w * w) + 4 * η := by
    have e : m - w * w * Q = (m - w2 * q) + (w2 * q - w * w * Q) := by ring
    rw [e]
    have a1 := abs_add_le (m - w2 * q) (w2 * q - w * w * Q)
    have h1 := mul_le_mul_of_nonneg_left hw2q (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [a1, hm, hE6, h1, hww0, hη0]
  -- `m + a - Y`
  have hD : |m + a - Y| ≤ εC + ET + Es + Ea + φ * |w| + 3 / 2 * Ew + 7 / 2 ^ 53 * (w * w) +
      4 * η := by
    have e : m + a - Y = (m - w * w * Q) + (a - (w * C0 + s)) + (s - (k * C + T)) +
        (w * C0 + (k * C + T) + w * w * Q - Y) := by ring
    rw [e]
    have b1 := abs_add_le ((m - w * w * Q) + (a - (w * C0 + s)) + (s - (k * C + T)))
      (w * C0 + (k * C + T) + w * w * Q - Y)
    have b2 := abs_add_le ((m - w * w * Q) + (a - (w * C0 + s))) (s - (k * C + T))
    have b3 := abs_add_le (m - w * w * Q) (a - (w * C0 + s))
    linarith only [b1, b2, b3, hmQ, ha, hs, hV]
  have hma : |m + a| ≤ |Y| + (εC + ET + Es + Ea + φ * |w| + 3 / 2 * Ew + 7 / 2 ^ 53 * (w * w) +
      4 * η) := by
    have := abs_sub_abs_le_abs_sub (m + a) Y; linarith only [this, hD]
  have h1 := mul_le_mul_of_nonneg_left hma (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have e : y - Y = (y - (m + a)) + (m + a - Y) := by ring
  rw [e]
  have := abs_add_le (y - (m + a)) (m + a - Y)
  linarith only [this, hy, hD, h1]

/-- `|w·C0| ≤ (3/2)·|w|`. -/
private theorem abs_mul_c0 {w C0 : ℝ} (hC0 : |C0| ≤ 3 / 2) : |w * C0| ≤ 3 / 2 * |w| := by
  rw [abs_mul, mul_comm |w| |C0|]; exact mul_le_mul_of_nonneg_right hC0 (abs_nonneg _)

/-- **Near `1`, `k = 0`**: `T = λ = 0`, `s = 0`, `w = w*`; `Y = log(1 + w)/L`. -/
theorem lrn_one_real {η L Y w s a w2 q Q C0 m y φ : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1)
    (hY : Y = Real.log (1 + w) / L) (hwW : |w| ≤ 1 / 380) (hs : s = 0) (hC0 : |C0| ≤ 3 / 2)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ 2 / 2 ^ 53 * |w * C0| + 1 / 2 ^ 53 * |w * C0 + s| + 3 * η)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hφ0 : 0 ≤ φ)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 4096 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hlg := abs_log_one_add_ge380 hwW
  have hYa : |Y| = |Real.log (1 + w)| / L := by rw [hY, abs_div, abs_of_pos hL0]
  have hwG : |w| ≤ 381 / 380 * (L * |Y|) := by
    rw [hYa, mul_div_cancel₀ _ hL0.ne']; linarith only [hlg]
  have hG0 := abs_nonneg Y
  have hLG : L * |Y| ≤ |Y| := mul_le_of_le_one_left hG0 hL1
  have hwC := abs_mul_c0 (w := w) hC0
  have ha' : |a - (w * C0 + s)| ≤ 9 / 2 / 2 ^ 53 * |w| + 3 * η := by
    rw [hs, add_zero] at ha ⊢; linarith only [ha, hwC]
  have h := lrn_assemble (Y := Y) (k := 0) (C := 0) (Lb := 0) (T := 0) (lam := 0) (ws := w) (s := s)
    (εC := 0) (Es := 0) (ET := 0) (Ew := 0) hη0 hL (by rw [hY]; ring) (by simp)
    (hwW.trans (by norm_num)) (hwW.trans (by norm_num)) (by simp) (by rw [hs]; simp) (by simp)
    hw2 hq hQ ha' hm hy hP
  have hw0 := abs_nonneg w
  have hww : w * w ≤ 1 / 380 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have h1 : φ * |w| ≤ 381 / 380 * (φ * (L * |Y|)) := by
    have := mul_le_mul_of_nonneg_left hwG hφ0; linarith only [this]
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hφw : 0 ≤ φ * |w| := mul_nonneg hφ0 hw0
  linarith only [h, h1, hww, hwG, hLG, hφLG, hφw, hG0, hw0, hη0]

/-- **Off `1`, `k = 0`**: `s = T`, and `|log z| = L·|Y| ≥ 1/386` with `|w*| ≤ 1/256`. -/
theorem lrn_far_real {η L Y T lam ws w s a w2 q Q C0 m y φ : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1)
    (hY : Y = lam + Real.log (1 + ws) / L) (hYm : 1 / 386 ≤ L * |Y|)
    (hw : |w - ws| ≤ 3 / 2 ^ 53) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 256)
    (hT : |T - lam| ≤ |T| / 2 ^ 53 + 1 / 2 ^ 94) (hs : s = T) (hC0 : |C0| ≤ 3 / 2)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ 2 / 2 ^ 53 * |w * C0| + 1 / 2 ^ 53 * |w * C0 + s| + 3 * η)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 4096 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hG0 := abs_nonneg Y
  have hG1 : 1 / 386 ≤ |Y| := by nlinarith only [hYm, hL1, hG0]
  have hwsG : |ws| ≤ 386 / 256 * (L * |Y|) := by linarith only [hwsW, hYm]
  -- `|λ| ≤ 2.514·|Y|`
  have hlw := abs_log_one_add_le255 (hwsW.trans (by norm_num))
  have hwsL : |ws| / L ≤ 386 / 256 * |Y| := by
    rw [div_le_iff₀ hL0]; linarith only [hwsG]
  have hlwL : |Real.log (1 + ws) / L| ≤ 255 / 254 * (386 / 256 * |Y|) := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hwsG (by norm_num : (0 : ℝ) ≤ 255 / 254)
    linarith only [hlw, this]
  have hlam : |lam| ≤ |Y| + 255 / 254 * (386 / 256 * |Y|) := by
    have e : lam = Y - Real.log (1 + ws) / L := by rw [hY]; ring
    rw [e]; have := abs_sub Y (Real.log (1 + ws) / L); linarith only [this, hlwL]
  have h94 : (1 : ℝ) / 2 ^ 94 ≤ |Y| / 2 ^ 80 := by
    have : (1 : ℝ) / 2 ^ 94 ≤ 1 / 386 / 2 ^ 80 := by norm_num
    linarith only [this, hG1]
  have hTb : |T| ≤ 2515 / 1000 * |Y| := by
    have := abs_sub_abs_le_abs_sub T lam
    have hT0 := abs_nonneg T
    have : |T| * (1 - 1 / 2 ^ 53) ≤ |Y| + 255 / 254 * (386 / 256 * |Y|) + |Y| / 2 ^ 80 := by
      linarith only [this, hT, hlam, h94]
    nlinarith only [this, hG0, hT0]
  -- `a`
  have hwC := abs_mul_c0 (w := w) hC0
  have hw0 := abs_nonneg w
  have hwY : |w| ≤ 386 / 254 * |Y| := by linarith only [hwW, hG1]
  have hwCs : |w * C0 + s| ≤ 5 * |Y| := by
    rw [hs]; have := abs_add_le (w * C0) T; linarith only [this, hwC, hwY, hTb, hG0]
  have ha' : |a - (w * C0 + s)| ≤ 10 / 2 ^ 53 * |Y| + 3 * η := by
    linarith only [ha, hwC, hwY, hwCs, hG0]
  have h := lrn_assemble (Y := Y) (k := 0) (C := 0) (Lb := 0) (s := s) (εC := 0) (Es := 0)
    (ET := |T| / 2 ^ 53 + 1 / 2 ^ 94) (Ew := 3 / 2 ^ 53) hη0 hL (by rw [hY]; ring) hw hwW
    (hwsW.trans (by norm_num)) hT (by rw [hs]; simp) (by simp) hw2 hq hQ ha' hm hy hP
  -- `φ·|w|`
  have h1 : φ * |w| ≤ 386 / 256 * (φ * (L * |Y|)) + 3 / 2 ^ 73 := by
    have h2 : |w| ≤ |ws| + 3 / 2 ^ 53 := by
      have := abs_sub_abs_le_abs_sub w ws; linarith only [this, hw]
    have h3 := mul_le_mul_of_nonneg_left
      (h2.trans (by linarith only [hwsG] : |ws| + 3 / 2 ^ 53 ≤ 386 / 256 * (L * |Y|) + 3 / 2 ^ 53))
      hφ0
    have h4 : φ * (3 / 2 ^ 53) ≤ 3 / 2 ^ 73 := by
      have := mul_le_mul_of_nonneg_right hφ (by norm_num : (0 : ℝ) ≤ 3 / 2 ^ 53)
      linarith only [this]
    linarith only [h3, h4]
  have h73 : (3 : ℝ) / 2 ^ 73 ≤ |Y| / 2 ^ 53 := by
    have : (3 : ℝ) / 2 ^ 73 ≤ 1 / 386 / 2 ^ 53 := by norm_num
    linarith only [this, hG1]
  have hww : w * w ≤ 1 / 255 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hφw : 0 ≤ φ * |w| := mul_nonneg hφ0 hw0
  linarith only [h, h1, h73, hww, hwY, hTb, h94, hG1, hφLG, hφw, hG0, hw0, hη0]

/-- **`k ≠ 0`**: `|Y| ≥ 0.26·|k|`, `|T| ≤ 0.52`, `|C - Lb| ≤ 2^-55`. -/
theorem lrn_k_real {η L Y k C Lb T lam ws w s a w2 q Q C0 m y φ : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 1000) (hL : 69 / 100 ≤ L)
    (hY : Y = k * Lb + lam + Real.log (1 + ws) / L) (hk1 : 1 ≤ |k|) (hGk : 26 / 100 * |k| ≤ |Y|)
    (hw : |w - ws| ≤ 3 / 2 ^ 53) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 255)
    (hT : |T - lam| ≤ |T| / 2 ^ 53 + 1 / 2 ^ 94) (hTb : |T| ≤ 52 / 100)
    (hC : |C - Lb| ≤ 1 / 2 ^ 55) (hCa : |C| ≤ 1) (hC0 : |C0| ≤ 3 / 2)
    (hs : |s - (k * C + T)| ≤ 2 / 2 ^ 53 * |k * C| + 1 / 2 ^ 53 * |k * C + T| + 3 * η)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ 2 / 2 ^ 53 * |w * C0| + 1 / 2 ^ 53 * |w * C0 + s| + 3 * η)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hφ0 : 0 ≤ φ)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 4096 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hG0 := abs_nonneg Y
  have hG1 : 26 / 100 ≤ |Y| := by linarith only [hGk, hk1]
  have hk4 : |k| ≤ 4 * |Y| := by linarith only [hGk, hk1]
  -- `k·(C - Lb)`, `s`
  have hεC : |k * (C - Lb)| ≤ |Y| / 2 ^ 53 := by
    rw [abs_mul]
    have := mul_le_mul hk4 hC (abs_nonneg _) (by positivity)
    linarith only [this]
  have hkC : |k * C| ≤ 4 * |Y| := by
    rw [abs_mul]
    have := mul_le_mul hk4 hCa (abs_nonneg _) (by positivity)
    linarith only [this]
  have hkCT : |k * C + T| ≤ 6 * |Y| := by
    have := abs_add_le (k * C) T; linarith only [this, hkC, hTb, hG1]
  have hη1 : η ≤ |Y| / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 26 / 100 / 2 ^ 900 := by norm_num
    linarith only [this, hη, hG1]
  have hEs : |s - (k * C + T)| ≤ 14 / 2 ^ 53 * |Y| + 3 * η := by
    linarith only [hs, hkC, hkCT]
  have hsb : |s| ≤ 7 * |Y| := by
    have := abs_sub_abs_le_abs_sub s (k * C + T); linarith only [this, hEs, hkCT, hη1, hG0]
  -- `a`
  have hwC := abs_mul_c0 (w := w) hC0
  have hw0 := abs_nonneg w
  have hwY : |w| ≤ |Y| := by linarith only [hwW, hG1]
  have hwCs : |w * C0 + s| ≤ 9 * |Y| := by
    have := abs_add_le (w * C0) s; linarith only [this, hwC, hwY, hsb, hG0]
  have ha' : |a - (w * C0 + s)| ≤ 12 / 2 ^ 53 * |Y| + 3 * η := by
    linarith only [ha, hwC, hwY, hwCs, hG0]
  have h := lrn_assemble (εC := |Y| / 2 ^ 53) (Es := 14 / 2 ^ 53 * |Y| + 3 * η)
    (ET := |T| / 2 ^ 53 + 1 / 2 ^ 94) (Ew := 3 / 2 ^ 53) hη0 hL hY hw hwW hwsW hT hEs hεC hw2 hq
    hQ ha' hm hy hP
  have h1 : φ * |w| ≤ 22 / 1000 * (φ * (L * |Y|)) := by
    have : |w| ≤ 22 / 1000 * (L * |Y|) := by nlinarith only [hL, hG1, hwW]
    have := mul_le_mul_of_nonneg_left this hφ0; linarith only [this]
  have h94 : (1 : ℝ) / 2 ^ 94 ≤ |Y| / 2 ^ 53 := by
    have : (1 : ℝ) / 2 ^ 94 ≤ 26 / 100 / 2 ^ 53 := by norm_num
    linarith only [this, hG1]
  have hww : w * w ≤ 1 / 255 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hφw : 0 ≤ φ * |w| := mul_nonneg hφ0 hw0
  linarith only [h, h1, h94, hww, hwY, hTb, hG1, hφLG, hφw, hG0, hw0, hη0]

end Mathri.Log2
