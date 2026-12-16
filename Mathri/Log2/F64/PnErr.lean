/-
The error of the binary64 `log2_pN` and `log_pN` kernels (`Mathri.Log2.F64.PnFn`) on real numbers,
with `u = 2^-53`: every rounding within `u·|v| + η` of its argument `v`.

With `x = 2^k·z`, `1 + w* = z·R`, `λ = -log R / L` and `Y = log_b x = k·Lb + λ + log(1 + w*)/L`
(`Lb = log_b 2`), the kernel computes

    w = RN(w*),  w2 = RN(w·w),  q ≈ Q(w),  s = RN(k·C + T),  a = RN(w·C0 + s),  y = RN(w2·q + a)

* `lr_assemble`: `y - Y` splits into the roundings of `y`, `a` and `s`, `k·(C - Lb)`, `T - λ`, the
  error of `w2·q`, the polynomial's `w·(C0 + w·Q) - log(1 + w)/L` and `log(1 + w) - log(1 + w*)`;
  the roundings of `y` and `a` cost `u·|Y|` each, up to second-order terms.
* `lr_one_real`, `lr_far_real`, `lr_k_real`: the three cases of `Mathri.Log2.F64.PnCore` (`k = 0`
  near `1`; `k = 0` off `1`; `k ≠ 0`), each within `6.3u·|Y| + 1.51·φ·L·|Y| + 10η`.
-/
module

public import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

/-- `|log(1 + w)| ≤ (255/254)·|w|` for `|w| ≤ 1/255`. -/
theorem abs_log_one_add_le255 {w : ℝ} (hw : |w| ≤ 1 / 255) :
    |Real.log (1 + w)| ≤ 255 / 254 * |w| := by
  have := log_one_add_sub (a := w) (b := 0) hw (by simp) (by norm_num)
  simp only [add_zero, Real.log_one, sub_zero] at this
  have e : |w| / (1 - 1 / 255) = 255 / 254 * |w| := by ring
  linarith only [this, e]

set_option maxHeartbeats 1000000 in
/-- **The assembly**: `y` against `Y`, from the errors of each step. -/
theorem lr_assemble {η L G Y k C Lb T lam ws w s a w2 q Q C0 y φ εC Es ET Bws BL : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L)
    (hY : Y = k * Lb + lam + Real.log (1 + ws) / L) (hG : |Y| ≤ G)
    (hw : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + η) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 255)
    (hwsB : |ws| ≤ Bws) (hwsL : |ws| / L ≤ BL)
    (hT : |T - lam| ≤ ET) (hs : |s - (k * C + T)| ≤ Es) (hC : |k * (C - Lb)| ≤ εC)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ 1 / 2 ^ 53 * |w * C0 + s| + η)
    (hy : |y - (w2 * q + a)| ≤ 1 / 2 ^ 53 * |w2 * q + a| + η)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ (1 + 1 / 2 ^ 40) * (εC + Es + ET) + (1 + 1 / 2 ^ 40) * (φ * Bws) +
      1005 / 1000 / 2 ^ 53 * BL + (2 + 1 / 2 ^ 40) / 2 ^ 53 * G + 315 / 10000 / 2 ^ 53 * Bws +
        8 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hBws0 : 0 ≤ Bws := (abs_nonneg _).trans hwsB
  have hεC0 : 0 ≤ εC := (abs_nonneg _).trans hC
  have hEs0 : 0 ≤ Es := (abs_nonneg _).trans hs
  have hET0 : 0 ≤ ET := (abs_nonneg _).trans hT
  have hG0 : 0 ≤ G := (abs_nonneg _).trans hG
  have hBL0 : 0 ≤ BL := (div_nonneg (abs_nonneg _) hL0.le).trans hwsL
  -- `|w| ≤ Bw`, `w² ≤ Bw/255`
  have hwB : |w| ≤ Bws + Bws / 2 ^ 53 + η := by
    have := abs_sub_abs_le_abs_sub w ws
    linarith only [this, hw, hwsB, mul_le_mul_of_nonneg_left hwsB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)]
  have hww0 : 0 ≤ w * w := mul_self_nonneg w
  have hww : w * w ≤ (Bws + Bws / 2 ^ 53 + η) / 255 := by
    rw [← abs_mul_abs_self w]
    have := mul_le_mul hwW hwB (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hwwB : w * w ≤ 1 / 255 ^ 2 := by
    rw [← abs_mul_abs_self w]
    have := mul_le_mul hwW hwW (abs_nonneg _) (by norm_num)
    linarith only [this]
  rw [abs_of_nonneg hww0] at hw2
  -- `φ·|w|`
  have hφw : φ * |w| ≤ (1 + 1 / 2 ^ 53) * (φ * Bws) + η / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_left hwB hφ0
    have h2 : φ * η ≤ η / 2 ^ 20 := by
      have := mul_le_mul_of_nonneg_right hφ hη0; linarith only [this]
    linarith only [this, h2]
  -- `log(1 + w) - log(1 + w*)`
  have hl := log_one_add_sub hwW hwsW (by norm_num : (1 : ℝ) / 255 < 1)
  have hEw : |Real.log (1 + w) / L - Real.log (1 + ws) / L| ≤
      255 / 254 / 2 ^ 53 * BL + 3 / 2 * η := by
    rw [← sub_div, abs_div, abs_of_pos hL0]
    have h1 : |Real.log (1 + w) - Real.log (1 + ws)| ≤ 255 / 254 * (1 / 2 ^ 53 * |ws| + η) := by
      have e : |w - ws| / (1 - 1 / 255) = 255 / 254 * |w - ws| := by ring
      linarith only [hl, e, hw]
    rw [div_le_iff₀ hL0]
    have h2 : |ws| ≤ BL * L := by rwa [div_le_iff₀ hL0] at hwsL
    have h3 : 255 / 254 / 2 ^ 53 * BL * L + 3 / 2 * η * L ≥
        255 / 254 * (1 / 2 ^ 53 * |ws| + η) := by
      have h4 : 255 / 254 * η ≤ 3 / 2 * η * L := by nlinarith only [hη0, hL]
      have h5 : 255 / 254 / 2 ^ 53 * |ws| ≤ 255 / 254 / 2 ^ 53 * BL * L := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 255 / 254 / 2 ^ 53)
        linarith only [this]
      linarith only [h4, h5]
    have e : (255 / 254 / 2 ^ 53 * BL + 3 / 2 * η) * L = 255 / 254 / 2 ^ 53 * BL * L + 3 / 2 * η * L := by
      ring
    linarith only [h1, h3, e]
  -- `V = w·C0 + k·C + T` against `Y`
  have hV : |w * C0 + (k * C + T) - Y| ≤
      εC + ET + φ * |w| + (255 / 254 / 2 ^ 53 * BL + 3 / 2 * η) + w * w := by
    have e : w * C0 + (k * C + T) - Y = k * (C - Lb) + (T - lam) +
        (w * (C0 + w * Q) - Real.log (1 + w) / L) +
        (Real.log (1 + w) / L - Real.log (1 + ws) / L) - w * w * Q := by rw [hY]; ring
    rw [e]
    have h1 : |w * w * Q| ≤ w * w := by
      rw [abs_mul, abs_of_nonneg hww0]; exact mul_le_of_le_one_right hww0 hQ
    have a1 := abs_sub (k * (C - Lb) + (T - lam) + (w * (C0 + w * Q) - Real.log (1 + w) / L) +
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)) (w * w * Q)
    have a2 := abs_add_le (k * (C - Lb) + (T - lam) + (w * (C0 + w * Q) - Real.log (1 + w) / L))
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)
    have a3 := abs_add_le (k * (C - Lb) + (T - lam)) (w * (C0 + w * Q) - Real.log (1 + w) / L)
    have a4 := abs_add_le (k * (C - Lb)) (T - lam)
    linarith only [a1, a2, a3, a4, h1, hC, hT, hP, hEw]
  obtain ⟨D, hD⟩ : ∃ D, D = εC + ET + φ * |w| + (255 / 254 / 2 ^ 53 * BL + 3 / 2 * η) + w * w :=
    ⟨_, rfl⟩
  rw [← hD] at hV
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hV
  -- `M ≥ |w·C0 + s|`
  have hM : |w * C0 + s| ≤ G + D + Es := by
    have e : w * C0 + s = Y + (w * C0 + (k * C + T) - Y) + (s - (k * C + T)) := by ring
    rw [e]
    have a1 := abs_add_le (Y + (w * C0 + (k * C + T) - Y)) (s - (k * C + T))
    have a2 := abs_add_le Y (w * C0 + (k * C + T) - Y)
    linarith only [a1, a2, hG, hV, hs]
  have hEa : |a - (w * C0 + s)| ≤ 1 / 2 ^ 53 * (G + D + Es) + η :=
    rnd_abs (by norm_num) ha hM
  -- `|w2·q + a|`
  have hw2b : |w2| ≤ w * w + w * w / 2 ^ 53 + η := by
    have := abs_sub_abs_le_abs_sub w2 (w * w)
    rw [abs_of_nonneg hww0] at this; linarith only [this, hw2]
  have hqb : |q| ≤ 1 + 4 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  have hw2q : |w2 * q| ≤ (w * w + w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul hw2b hqb (abs_nonneg _) (by positivity)
  have hya : |w2 * q + a| ≤ (w * w + w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) +
      (G + D + Es) + (1 / 2 ^ 53 * (G + D + Es) + η) := by
    have a1 := abs_add_le (w2 * q) a
    have a2 := abs_sub_abs_le_abs_sub a (w * C0 + s)
    linarith only [a1, a2, hw2q, hM, hEa]
  have hEy := rnd_abs (by norm_num) hy hya
  -- `w2·q - w²·Q`
  have hE6 : |w2 * q - w * w * Q| ≤ (w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) + 4 / 2 ^ 53 * (w * w) := by
    have e : w2 * q - w * w * Q = (w2 - w * w) * q + w * w * (q - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hww0]
    have h1 : |w2 - w * w| * |q| ≤ (w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) :=
      mul_le_mul (by linarith only [hw2]) hqb (abs_nonneg _) (by positivity)
    have h2 : w * w * |q - Q| ≤ w * w * (4 / 2 ^ 53) := mul_le_mul_of_nonneg_left hq hww0
    linarith only [h1, h2]
  -- the sum
  have hsplit : y - Y = (y - (w2 * q + a)) + (a - (w * C0 + s)) + (s - (k * C + T)) +
      (w2 * q - w * w * Q) + (w * C0 + (k * C + T) - Y) - (w * C0 + (k * C + T) - Y) +
      (w * C0 + (k * C + T) + w * w * Q - Y) := by ring
  have hV2 : |w * C0 + (k * C + T) + w * w * Q - Y| ≤
      εC + ET + φ * |w| + (255 / 254 / 2 ^ 53 * BL + 3 / 2 * η) := by
    have e : w * C0 + (k * C + T) + w * w * Q - Y = k * (C - Lb) + (T - lam) +
        (w * (C0 + w * Q) - Real.log (1 + w) / L) +
        (Real.log (1 + w) / L - Real.log (1 + ws) / L) := by rw [hY]; ring
    rw [e]
    have a2 := abs_add_le (k * (C - Lb) + (T - lam) + (w * (C0 + w * Q) - Real.log (1 + w) / L))
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)
    have a3 := abs_add_le (k * (C - Lb) + (T - lam)) (w * (C0 + w * Q) - Real.log (1 + w) / L)
    have a4 := abs_add_le (k * (C - Lb)) (T - lam)
    linarith only [a2, a3, a4, hC, hT, hP, hEw]
  have hsplit' : y - Y = (y - (w2 * q + a)) + (a - (w * C0 + s)) + (s - (k * C + T)) +
      (w2 * q - w * w * Q) + (w * C0 + (k * C + T) + w * w * Q - Y) := by ring
  rw [hsplit']
  have b1 := abs_add_le ((y - (w2 * q + a)) + (a - (w * C0 + s)) + (s - (k * C + T)) +
      (w2 * q - w * w * Q)) (w * C0 + (k * C + T) + w * w * Q - Y)
  have b2 := abs_add_le ((y - (w2 * q + a)) + (a - (w * C0 + s)) + (s - (k * C + T)))
    (w2 * q - w * w * Q)
  have b3 := abs_add_le ((y - (w2 * q + a)) + (a - (w * C0 + s))) (s - (k * C + T))
  have b4 := abs_add_le (y - (w2 * q + a)) (a - (w * C0 + s))
  -- second-order terms
  have hηs : η / 2 ^ 20 ≤ η := by linarith only [hη0]
  have hφB : φ * Bws ≤ Bws / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hφ hBws0; linarith only [this]
  have hηw : η * (4 / 2 ^ 53) ≤ η := by linarith only [hη0]
  have hwwu : w * w / 2 ^ 53 * (4 / 2 ^ 53) ≤ w * w / 2 ^ 100 := by linarith only [hww0]
  have tot : |y - (w2 * q + a) + (a - (w * C0 + s)) + (s - (k * C + T)) + (w2 * q - w * w * Q) +
      (w * C0 + (k * C + T) + w * w * Q - Y)| ≤
      (1 / 2 ^ 53 * ((w * w + w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) + (G + D + Es) +
        (1 / 2 ^ 53 * (G + D + Es) + η)) + η) + (1 / 2 ^ 53 * (G + D + Es) + η) + Es +
      ((w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) + 4 / 2 ^ 53 * (w * w)) +
      (εC + ET + φ * |w| + (255 / 254 / 2 ^ 53 * BL + 3 / 2 * η)) := by
    linarith only [b1, b2, b3, b4, hEy, hEa, hs, hE6, hV2]
  rw [hD] at tot
  linarith only [tot, hφw, hww, hηs, hφB, hηw, hwwu, hww0, hη0, hBws0, hεC0, hEs0, hET0, hG0, hBL0,
    hφ0, hwwB, mul_nonneg hφ0 hBws0, mul_nonneg hφ0 (abs_nonneg w)]

/-- `|log(1 + w)| ≥ (380/381)·|w|` for `|w| ≤ 1/380`. -/
theorem abs_log_one_add_ge380 {w : ℝ} (hw : |w| ≤ 1 / 380) : 380 / 381 * |w| ≤ |Real.log (1 + w)| := by
  obtain ⟨n1, n2⟩ := abs_le.1 hw
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds (by linarith only [n1] : (0 : ℝ) < 1 + w)
  rcases le_or_gt 0 w with h | h
  · have e : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
    rw [e] at l1
    have : 380 / 381 * w ≤ w / (1 + w) := by
      rw [le_div_iff₀ (by linarith only [h])]; nlinarith
    rw [abs_of_nonneg h]; exact this.trans (l1.trans (le_abs_self _))
  · rw [abs_of_neg h, abs_of_nonpos (by linarith only [l2, h] : Real.log (1 + w) ≤ 0)]
    linarith only [l2, h]

/-- **Near `1`, `k = 0`**: `T = λ = 0`, `s = 0`, `w = w*`; `Y = log(1 + w)/L`. -/
theorem lr_one_real {η L Y w s a w2 q Q C0 y φ : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1)
    (hY : Y = Real.log (1 + w) / L) (hwW : |w| ≤ 1 / 380) (hs : s = 0)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ 1 / 2 ^ 53 * |w * C0 + s| + η)
    (hy : |y - (w2 * q + a)| ≤ 1 / 2 ^ 53 * |w2 * q + a| + η)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 63 / 10 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 10 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hlg := abs_log_one_add_ge380 hwW
  have hYa : |Y| = |Real.log (1 + w)| / L := by rw [hY, abs_div, abs_of_pos hL0]
  have hwG : |w| ≤ 381 / 380 * (L * |Y|) := by
    rw [hYa, mul_div_cancel₀ _ hL0.ne']; linarith only [hlg]
  have hwL : |w| / L ≤ 381 / 380 * |Y| := by
    rw [div_le_iff₀ hL0]; linarith only [hwG]
  have h := lr_assemble (k := 0) (C := 0) (Lb := 0) (T := 0) (lam := 0) (ws := w) (s := s)
    (εC := 0) (Es := 0) (ET := 0) (Bws := |w|) (BL := |w| / L) (G := |Y|) hη0 hL
    (by rw [hY]; ring) le_rfl (by simp only [sub_self, abs_zero]; positivity)
    (hwW.trans (by norm_num)) (hwW.trans (by norm_num)) le_rfl le_rfl (by simp)
    (by rw [hs]; simp) (by simp) hw2 hq hQ ha hy hφ0 hφ hP
  have h1 : φ * |w| ≤ 381 / 380 * (φ * (L * |Y|)) := by
    have := mul_le_mul_of_nonneg_left hwG hφ0; linarith only [this]
  have hG0 := abs_nonneg Y
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hw0 := abs_nonneg w
  have hLG : L * |Y| ≤ |Y| := mul_le_of_le_one_left hG0 hL1
  linarith only [h, h1, hwL, hwG, hφLG, hG0, hL1, hw0, hLG, hη0]

/-- **Off `1`, `k = 0`**: `s = T`, and `|log z| = L·|Y| ≥ 1/386` with `|w*| ≤ 1/256`. -/
theorem lr_far_real {η L Y T lam ws w s a w2 q Q C0 y φ : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1)
    (hY : Y = lam + Real.log (1 + ws) / L) (hYm : 1 / 386 ≤ L * |Y|)
    (hw : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + η) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 256)
    (hT : |T - lam| ≤ |T| / 2 ^ 53 + 1 / 2 ^ 94) (hs : s = T)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ 1 / 2 ^ 53 * |w * C0 + s| + η)
    (hy : |y - (w2 * q + a)| ≤ 1 / 2 ^ 53 * |w2 * q + a| + η)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 63 / 10 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 10 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hG0 := abs_nonneg Y
  have hG1 : 1 / 386 ≤ |Y| := by nlinarith only [hYm, hL1, hG0]
  have hwsG : |ws| ≤ 386 / 256 * (L * |Y|) := by linarith only [hwsW, hYm]
  have hwsL : |ws| / L ≤ 386 / 256 * |Y| := by
    rw [div_le_iff₀ hL0]; linarith only [hwsG]
  -- `|λ| ≤ 2.514·|Y|`
  have hlw := abs_log_one_add_le255 (hwsW.trans (by norm_num))
  have hlwL : |Real.log (1 + ws) / L| ≤ 255 / 254 * (386 / 256 * |Y|) := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hwsG (by norm_num : (0 : ℝ) ≤ 255 / 254)
    linarith only [hlw, this]
  have hlam : |lam| ≤ |Y| + 255 / 254 * (386 / 256 * |Y|) := by
    have e : lam = Y - Real.log (1 + ws) / L := by rw [hY]; ring
    rw [e]; have := abs_sub Y (Real.log (1 + ws) / L); linarith only [this, hlwL]
  have hTb : |T| ≤ 2515 / 1000 * |Y| := by
    have := abs_sub_abs_le_abs_sub T lam
    have h94 : (1 : ℝ) / 2 ^ 94 ≤ |Y| / 2 ^ 80 := by
      have : (1 : ℝ) / 2 ^ 94 ≤ 1 / 386 / 2 ^ 80 := by norm_num
      linarith only [this, hG1]
    have hT0 := abs_nonneg T
    have : |T| * (1 - 1 / 2 ^ 53) ≤ |Y| + 255 / 254 * (386 / 256 * |Y|) + |Y| / 2 ^ 80 := by
      linarith only [this, hT, hlam, h94]
    nlinarith only [this, hG0, hT0]
  have h := lr_assemble (k := 0) (C := 0) (Lb := 0) (s := s) (εC := 0) (Es := 0)
    (ET := |T| / 2 ^ 53 + 1 / 2 ^ 94) (Bws := |ws|) (BL := |ws| / L) (G := |Y|) hη0 hL
    (by rw [hY]; ring) le_rfl hw hwW (hwsW.trans (by norm_num)) le_rfl le_rfl hT
    (by rw [hs]; simp) (by simp) hw2 hq hQ ha hy hφ0 hφ hP
  have h1 : φ * |ws| ≤ 386 / 256 * (φ * (L * |Y|)) := by
    have := mul_le_mul_of_nonneg_left hwsG hφ0; linarith only [this]
  have h94 : (1 : ℝ) / 2 ^ 94 ≤ |Y| / 2 ^ 80 := by
    have : (1 : ℝ) / 2 ^ 94 ≤ 1 / 386 / 2 ^ 80 := by norm_num
    linarith only [this, hG1]
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hws0 := abs_nonneg ws
  have hwsG' : |ws| ≤ 386 / 256 * |Y| := by nlinarith only [hwsG, hL1, hG0]
  linarith only [h, h1, hwsL, hwsG', hφLG, hG0, hTb, h94, hws0, hη0]

/-- **`k ≠ 0`**: `|Y| ≥ 0.26·|k|`, `|T| ≤ 0.52`, `|C - Lb| ≤ 2^-55`. -/
theorem lr_k_real {η L Y k C Lb T lam ws w s a w2 q Q C0 y φ : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L)
    (hY : Y = k * Lb + lam + Real.log (1 + ws) / L) (hk1 : 1 ≤ |k|) (hGk : 26 / 100 * |k| ≤ |Y|)
    (hw : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + η) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 255)
    (hT : |T - lam| ≤ |T| / 2 ^ 53 + 1 / 2 ^ 94) (hTb : |T| ≤ 52 / 100)
    (hC : |C - Lb| ≤ 1 / 2 ^ 55)
    (hs : |s - (k * C + T)| ≤ 1 / 2 ^ 53 * |k * C + T| + η)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ 1 / 2 ^ 53 * |w * C0 + s| + η)
    (hy : |y - (w2 * q + a)| ≤ 1 / 2 ^ 53 * |w2 * q + a| + η)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 63 / 10 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 10 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hG0 := abs_nonneg Y
  have hG1 : 26 / 100 ≤ |Y| := by linarith only [hGk, hk1]
  have hεC : |k * (C - Lb)| ≤ |Y| / (26 / 100) / 2 ^ 55 := by
    rw [abs_mul]
    have h2 := mul_le_mul_of_nonneg_right (show |k| ≤ |Y| / (26 / 100) by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hGk]) (abs_nonneg (C - Lb))
    have h3 := mul_le_mul_of_nonneg_left hC (show (0 : ℝ) ≤ |Y| / (26 / 100) by positivity)
    linarith only [h2, h3]
  have hwsL : |ws| / L ≤ 1 / 255 / (69 / 100) := by
    rw [div_le_iff₀ hL0]
    have : 1 / 255 / (69 / 100) * (69 / 100) ≤ 1 / 255 / (69 / 100) * L :=
      mul_le_mul_of_nonneg_left hL (by norm_num)
    linarith only [this, hwsW]
  have h94 : (1 : ℝ) / 2 ^ 94 ≤ |Y| / 2 ^ 90 := by
    have : (1 : ℝ) / 2 ^ 94 ≤ 26 / 100 / 2 ^ 90 := by norm_num
    linarith only [this, hG1]
  -- `|k·C + T|`
  have hlw := abs_log_one_add_le255 hwsW
  have hlwL : |Real.log (1 + ws) / L| ≤ 255 / 254 * (1 / 255 / (69 / 100)) := by
    rw [abs_div, abs_of_pos hL0]
    have : |Real.log (1 + ws)| / L ≤ 255 / 254 * |ws| / L := by
      apply div_le_div_of_nonneg_right _ hL0.le; linarith only [hlw]
    have e : 255 / 254 * |ws| / L = 255 / 254 * (|ws| / L) := by ring
    linarith only [this, e, hwsL]
  have hkCT : |k * C + T| ≤ |Y| + 255 / 254 * (1 / 255 / (69 / 100)) + |Y| / (26 / 100) / 2 ^ 55 +
      (|T| / 2 ^ 53 + 1 / 2 ^ 94) := by
    have e : k * C + T = Y - Real.log (1 + ws) / L + k * (C - Lb) + (T - lam) := by rw [hY]; ring
    rw [e]
    have a1 := abs_add_le (Y - Real.log (1 + ws) / L + k * (C - Lb)) (T - lam)
    have a2 := abs_add_le (Y - Real.log (1 + ws) / L) (k * (C - Lb))
    have a3 := abs_sub Y (Real.log (1 + ws) / L)
    linarith only [a1, a2, a3, hlwL, hεC, hT]
  have hEs : |s - (k * C + T)| ≤ 103 / 100 / 2 ^ 53 * |Y| + η := by
    have := mul_le_mul_of_nonneg_left hkCT (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, hs, hG1, hTb, h94, hG0]
  have h := lr_assemble (s := s) (εC := |Y| / (26 / 100) / 2 ^ 55) (Es := 103 / 100 / 2 ^ 53 * |Y| + η)
    (ET := |T| / 2 ^ 53 + 1 / 2 ^ 94) (Bws := 1 / 255) (BL := 1 / 255 / (69 / 100)) (G := |Y|)
    hη0 hL hY le_rfl hw hwW hwsW hwsW hwsL hT hEs hεC hw2 hq hQ ha hy hφ0 hφ hP
  have h1 : φ * (1 / 255) ≤ 22 / 1000 * (φ * (L * |Y|)) := by
    have : (1 : ℝ) / 255 ≤ 22 / 1000 * (L * |Y|) := by nlinarith only [hL, hG1]
    have := mul_le_mul_of_nonneg_left this hφ0; linarith only [this]
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  linarith only [h, h1, hφLG, hG0, hG1, hTb, h94, hη0]

end Mathri.Log2
