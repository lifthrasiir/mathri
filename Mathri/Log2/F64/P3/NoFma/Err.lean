/-
The error of the FMA-free binary64 `log2_p3` and `log_p3` (`Mathri.Log2.F64.P3.NoFma.Fn`) on real
numbers, with `u = 2^-53`: every rounding within `u·|v| + η` of its argument `v`.

With `Y = log_b x = k·Lb + λ + log(1 + w*)/L` as in `Mathri.Log2.F64.PnErr`, the kernel ends in
`y = RN(b + e)`, where `b + e - m` approximates `w·C0 + k·C + T` (`lr3n_tail2`, `lr3n_tailE`): the
roundings of size `|Y|` are those of `s ≈ k·C + T` (none when `k = 0`), of `b` and of `y`, as with an
FMA. `lrn_assemble` with `a = b + e - m` then gives the three cases of `Mathri.Log2.F64.PnCore`
(`lr3_one_real`, `lr3_far_real`, `lr3_k_real`), each within `7u·|Y| + 1.51·φ·L·|Y| + 16η`:

* near `1`: `2.6u·|Y|`;
* off `1`, `k = 0`: `|T| ≤ 2.52·|Y|` and `|w*|/L ≤ 1.51·|Y|`, about `6.1u·|Y|`;
* `k ≠ 0`: `|Y| ≥ 0.26·|k|`, `|T| ≤ 2·|Y|`, about `6.1u·|Y|`.
-/
module

public import Mathri.Log2.F64.NoFma.PnErr

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

/-! ## The sum `b + e` -/

set_option maxHeartbeats 1000000 in
/-- **Base 2** (`C = 1`): `b = RN(s + p)`, `e = RN(pe + m)`, `p + pe ≈ C0·w` split, `s ≈ S`. -/
theorem lr3n_tail2 {η S C0 w s p pe m b e M Es : ℝ} (hη1 : 1 / 2 ^ 190 ≤ η) (hC0 : |C0| ≤ 3 / 2)
    (hs : |s - S| ≤ Es)
    (hp : |C0 * w - p| ≤ 1 / 2 ^ 23 * (|C0| * |w|))
    (hpe : |pe - (C0 * w - p)| ≤ 1 / 2 ^ 73 * (|C0| * |w|) + 1 / 2 ^ 190)
    (hb : |b - (s + p)| ≤ 1 / 2 ^ 53 * |s + p| + η)
    (he : |e - (pe + m)| ≤ 1 / 2 ^ 53 * |pe + m| + η)
    (hm : |m| ≤ M) :
    |b + e - m - (w * C0 + S)| ≤ (1 + 1 / 2 ^ 53) * Es + 1 / 2 ^ 53 * |w * C0 + S| +
      |w| / 2 ^ 70 + 2 / 2 ^ 53 * M + 4 * η := by
  have hA : |C0| * |w| ≤ 3 / 2 * |w| := mul_le_mul_of_nonneg_right hC0 (abs_nonneg w)
  have hA0 : 0 ≤ |C0| * |w| := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg m).trans hm
  have hsp : |s + p| ≤ |w * C0 + S| + Es + 1 / 2 ^ 23 * (|C0| * |w|) := by
    have e1 : s + p = (w * C0 + S) + (s - S) - (C0 * w - p) := by ring
    rw [e1]
    have := abs_sub (w * C0 + S + (s - S)) (C0 * w - p)
    have := abs_add_le (w * C0 + S) (s - S)
    linarith
  have hpem : |pe + m| ≤ (1 / 2 ^ 23 + 1 / 2 ^ 73) * (|C0| * |w|) + 1 / 2 ^ 190 + M := by
    have := abs_add_le pe m
    have h1 : |pe| ≤ |C0 * w - p| + |pe - (C0 * w - p)| := by
      have := abs_add_le (C0 * w - p) (pe - (C0 * w - p))
      rwa [show C0 * w - p + (pe - (C0 * w - p)) = pe by ring] at this
    linarith
  have e2 : b + e - m - (w * C0 + S) = (b - (s + p)) + (e - (pe + m)) + (pe - (C0 * w - p)) +
      (s - S) := by ring
  rw [e2]
  have a1 := abs_add_le ((b - (s + p)) + (e - (pe + m)) + (pe - (C0 * w - p))) (s - S)
  have a2 := abs_add_le ((b - (s + p)) + (e - (pe + m))) (pe - (C0 * w - p))
  have a3 := abs_add_le (b - (s + p)) (e - (pe + m))
  have h1 := mul_le_mul_of_nonneg_left hsp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h2 := mul_le_mul_of_nonneg_left hpem (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have hw0 := abs_nonneg w
  linarith only [a1, a2, a3, h1, h2, hb, he, hpe, hs, hA, hA0, hM0, hη1, hw0]

set_option maxHeartbeats 1000000 in
/-- **Base `e`** (`C0 = 1`, `C = CH + CL`): `b = RN(s + w)`, `e = RN(l + m)`, `l = RN(k·CL)`,
`s ≈ k·CH + T`. -/
theorem lr3n_tailE {η k T CH CL w s l m b e M Es : ℝ} (hη0 : 0 ≤ η) (hCL : |CL| ≤ 1 / 2 ^ 25)
    (hs : |s - (k * CH + T)| ≤ Es)
    (hb : |b - (s + w)| ≤ 1 / 2 ^ 53 * |s + w| + η)
    (hl : |l - k * CL| ≤ 1 / 2 ^ 53 * |k * CL| + η)
    (he : |e - (l + m)| ≤ 1 / 2 ^ 53 * |l + m| + η)
    (hm : |m| ≤ M) :
    |b + e - m - (w * 1 + (k * (CH + CL) + T))| ≤ (1 + 1 / 2 ^ 53) * Es +
      1 / 2 ^ 53 * |w * 1 + (k * (CH + CL) + T)| + |k| / 2 ^ 75 + 2 / 2 ^ 53 * M + 4 * η := by
  have hM0 : 0 ≤ M := (abs_nonneg m).trans hm
  have hkl : |k * CL| ≤ |k| / 2 ^ 25 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hCL (abs_nonneg k); linarith only [this]
  have hk0 := abs_nonneg k
  have hsw : |s + w| ≤ |w * 1 + (k * (CH + CL) + T)| + Es + |k * CL| := by
    have e1 : s + w = (w * 1 + (k * (CH + CL) + T)) + (s - (k * CH + T)) - k * CL := by ring
    rw [e1]
    have := abs_sub (w * 1 + (k * (CH + CL) + T) + (s - (k * CH + T))) (k * CL)
    have := abs_add_le (w * 1 + (k * (CH + CL) + T)) (s - (k * CH + T))
    linarith
  have hlm : |l + m| ≤ |k * CL| + (1 / 2 ^ 53 * |k * CL| + η) + M := by
    have := abs_add_le l m
    have h1 : |l| ≤ |k * CL| + |l - k * CL| := by
      have := abs_add_le (k * CL) (l - k * CL)
      rwa [show k * CL + (l - k * CL) = l by ring] at this
    linarith
  have e2 : b + e - m - (w * 1 + (k * (CH + CL) + T)) = (b - (s + w)) + (e - (l + m)) +
      (l - k * CL) + (s - (k * CH + T)) := by ring
  rw [e2]
  have a1 := abs_add_le ((b - (s + w)) + (e - (l + m)) + (l - k * CL)) (s - (k * CH + T))
  have a2 := abs_add_le ((b - (s + w)) + (e - (l + m))) (l - k * CL)
  have a3 := abs_add_le (b - (s + w)) (e - (l + m))
  have h1 := mul_le_mul_of_nonneg_left hsw (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h2 := mul_le_mul_of_nonneg_left hlm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have hkl0 := abs_nonneg (k * CL)
  linarith only [a1, a2, a3, h1, h2, hb, he, hl, hs, hkl, hkl0, hk0, hM0, hη0]

/-! ## The three cases -/

/-- `|w·C0| ≤ (3/2)·|w|`. -/
private theorem abs_mul_c0 {w C0 : ℝ} (hC0 : |C0| ≤ 3 / 2) : |w * C0| ≤ 3 / 2 * |w| := by
  rw [abs_mul, mul_comm |w| |C0|]; exact mul_le_mul_of_nonneg_right hC0 (abs_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **Near `1`, `k = 0`**: `T = λ = 0`, `w = w*`; `Y = log(1 + w)/L`. -/
theorem lr3_one_real {η L Y w a w2 q Q C0 m y φ M : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1)
    (hY : Y = Real.log (1 + w) / L) (hwW : |w| ≤ 1 / 380) (hC0 : |C0| ≤ 3 / 2)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - w * C0| ≤ 1 / 2 ^ 53 * |w * C0| + |w| / 2 ^ 70 + 2 / 2 ^ 53 * M + 4 * η)
    (hM : M ≤ 2 * (w * w) + 3 * η)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hφ0 : 0 ≤ φ)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 7 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hlg := abs_log_one_add_ge380 hwW
  have hYa : |Y| = |Real.log (1 + w)| / L := by rw [hY, abs_div, abs_of_pos hL0]
  have hwG : |w| ≤ 381 / 380 * (L * |Y|) := by
    rw [hYa, mul_div_cancel₀ _ hL0.ne']; linarith only [hlg]
  have hG0 := abs_nonneg Y
  have hLG : L * |Y| ≤ |Y| := mul_le_of_le_one_left hG0 hL1
  have hwC := abs_mul_c0 (w := w) hC0
  have h := lrn_assemble (Y := Y) (k := 0) (C := 0) (Lb := 0) (T := 0) (lam := 0) (ws := w) (s := 0)
    (εC := 0) (Es := 0) (ET := 0) (Ew := 0) hη0 hL (by rw [hY]; ring) (by simp)
    (hwW.trans (by norm_num)) (hwW.trans (by norm_num)) (by simp) (by simp) (by simp)
    hw2 hq hQ (Ea := 1 / 2 ^ 53 * |w * C0| + |w| / 2 ^ 70 + 2 / 2 ^ 53 * M + 4 * η)
    (by rw [add_zero]; exact ha) hm hy hP
  have hz : 255 / 254 * ((0 : ℝ) / L) = 0 := by simp
  have hw0 := abs_nonneg w
  have hww : w * w ≤ 1 / 380 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have h1 : φ * |w| ≤ 381 / 380 * (φ * (L * |Y|)) := by
    have := mul_le_mul_of_nonneg_left hwG hφ0; linarith only [this]
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hφw : 0 ≤ φ * |w| := mul_nonneg hφ0 hw0
  linarith only [h, ha, hz, h1, hM, hwC, hww, hwG, hLG, hφLG, hφw, hG0, hw0, hη0]

set_option maxHeartbeats 2000000 in
/-- **Off `1`, `k = 0`**: `s = T`, and `|log z| = L·|Y| ≥ 1/386` with `|w*| ≤ 1/256`. -/
theorem lr3_far_real {η L Y T lam ws w a w2 q Q C0 m y φ M : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1)
    (hY : Y = lam + Real.log (1 + ws) / L) (hYm : 1 / 386 ≤ L * |Y|)
    (hw : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 256)
    (hT : |T - lam| ≤ |T| / 2 ^ 53 + 1 / 2 ^ 94)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + T)| ≤ 1 / 2 ^ 53 * |w * C0 + T| + |w| / 2 ^ 70 + 2 / 2 ^ 53 * M + 4 * η)
    (hM : M ≤ 2 * (w * w) + 3 * η)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 7 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * η := by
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
  -- `w ≠ w*`
  have hEwL : (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / L ≤ 386 / 256 / 2 ^ 53 * |Y| + 1 / 2 ^ 70 := by
    rw [div_le_iff₀ hL0]; nlinarith only [hwsG, hL]
  -- `V = w·C0 + T + w²·Q` against `Y`
  have hV := lrn_V (Y := Y) (k := 0) (C := 0) (Lb := 0) (εC := 0) hL (by rw [hY]; ring) hw hwW
    (hwsW.trans (by norm_num)) hT (by simp) hP
  have hww0 : 0 ≤ w * w := mul_self_nonneg w
  have hwwQ : |w * w * Q| ≤ w * w := by
    rw [abs_mul, abs_of_nonneg hww0]; exact mul_le_of_le_one_right hww0 hQ
  have hV0 : |w * C0 + T| ≤ |Y| + (|T| / 2 ^ 53 + 1 / 2 ^ 94) + φ * |w| +
      255 / 254 * ((1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / L) + w * w := by
    simp only [zero_mul, zero_add] at hV
    have e : w * C0 + T = (w * C0 + T + w * w * Q - Y) + Y - w * w * Q := by ring
    have h1 := abs_sub (w * C0 + T + w * w * Q - Y + Y) (w * w * Q)
    have h2 := abs_add_le (w * C0 + T + w * w * Q - Y) Y
    rw [← e] at h1
    linarith only [h1, h2, hV, hwwQ]
  have hu := mul_le_mul_of_nonneg_left hV0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h := lrn_assemble (Y := Y) (k := 0) (C := 0) (Lb := 0) (s := T) (εC := 0) (Es := 0)
    (ET := |T| / 2 ^ 53 + 1 / 2 ^ 94) (Ew := 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) hη0 hL
    (by rw [hY]; ring) hw hwW (hwsW.trans (by norm_num)) hT (by simp) (by simp) hw2 hq hQ ha hm hy hP
  -- `φ·|w|`
  have h1 : φ * |w| ≤ 1508 / 1000 * (φ * (L * |Y|)) + 1 / 2 ^ 91 := by
    have h2 : |w| ≤ |ws| + (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) := by
      have := abs_sub_abs_le_abs_sub w ws; linarith only [this, hw]
    have h3 : |w| ≤ 1508 / 1000 * (L * |Y|) + 1 / 2 ^ 71 := by
      have := abs_nonneg ws; linarith only [h2, hwsG, this, hYm]
    have h4 := mul_le_mul_of_nonneg_left h3 hφ0
    have h5 : φ * (1 / 2 ^ 71) ≤ 1 / 2 ^ 91 := by
      have := mul_le_mul_of_nonneg_right hφ (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 71)
      linarith only [this]
    linarith only [h4, h5]
  have h91 : (1 : ℝ) / 2 ^ 69 ≤ |Y| / 2 ^ 58 := by
    have : (1 : ℝ) / 2 ^ 69 ≤ 1 / 386 / 2 ^ 58 := by norm_num
    linarith only [this, hG1]
  have hw0 := abs_nonneg w
  have hwY : |w| ≤ 386 / 254 * |Y| := by linarith only [hwW, hG1]
  have hww : w * w ≤ 1 / 255 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hφw : 0 ≤ φ * |w| := mul_nonneg hφ0 hw0
  linarith only [h, hu, hM, hEwL, h1, h91, h94, hww, hwY, hTb, hG1, hφLG, hφw, hG0, hw0, hη0]

set_option maxHeartbeats 2000000 in
/-- **`k ≠ 0`**: `|Y| ≥ 0.26·|k|`, `|T| ≤ 0.52`, `|C - Lb| ≤ 2^-55`; `s` within `Es` of `k·C + T`. -/
theorem lr3_k_real {η L Y k C Lb T lam ws w a w2 q Q C0 m y φ M Es : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 100) (hL : 69 / 100 ≤ L)
    (hY : Y = k * Lb + lam + Real.log (1 + ws) / L) (hk1 : 1 ≤ |k|) (hGk : 26 / 100 * |k| ≤ |Y|)
    (hw : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 255)
    (hT : |T - lam| ≤ |T| / 2 ^ 53 + 1 / 2 ^ 94) (hTb : |T| ≤ 52 / 100)
    (hC : |C - Lb| ≤ 1 / 2 ^ 55) (hC0 : |C0| ≤ 3 / 2)
    (hEs : Es ≤ 1 / 2 ^ 53 * |k * C + T| + |k| / 2 ^ 70 + η)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + (k * C + T))| ≤ (1 + 1 / 2 ^ 53) * Es +
      1 / 2 ^ 53 * |w * C0 + (k * C + T)| + |w| / 2 ^ 70 + |k| / 2 ^ 75 + 2 / 2 ^ 53 * M + 4 * η)
    (hM : M ≤ 2 * (w * w) + 3 * η)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hφ0 : 0 ≤ φ)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 7 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * η := by
  have hL0 : 0 < L := by linarith only [hL]
  have hG0 := abs_nonneg Y
  have hG1 : 26 / 100 ≤ |Y| := by linarith only [hGk, hk1]
  have hk4 : |k| ≤ 4 * |Y| := by linarith only [hGk, hk1]
  have hεC : |k * (C - Lb)| ≤ |Y| / 2 ^ 53 := by
    rw [abs_mul]
    have := mul_le_mul hk4 hC (abs_nonneg _) (by positivity)
    linarith only [this]
  have hEw0 : (0 : ℝ) ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71 := by positivity
  have hEw := ew_div hEw0 hL
  -- `V = w·C0 + k·C + T + w²·Q` against `Y`
  have hV := lrn_V hL hY hw hwW hwsW hT hεC hP
  have hww0 : 0 ≤ w * w := mul_self_nonneg w
  have hwwQ : |w * w * Q| ≤ w * w := by
    rw [abs_mul, abs_of_nonneg hww0]; exact mul_le_of_le_one_right hww0 hQ
  have hV0 : |w * C0 + (k * C + T)| ≤ |Y| + |Y| / 2 ^ 53 + (|T| / 2 ^ 53 + 1 / 2 ^ 94) + φ * |w| +
      255 / 254 * ((1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / L) + w * w := by
    have e : w * C0 + (k * C + T) = (w * C0 + (k * C + T) + w * w * Q - Y) + Y - w * w * Q := by
      ring
    rw [e]
    have := abs_sub (w * C0 + (k * C + T) + w * w * Q - Y + Y) (w * w * Q)
    have := abs_add_le (w * C0 + (k * C + T) + w * w * Q - Y) Y
    linarith
  have hwC := abs_mul_c0 (w := w) hC0
  have hkCT : |k * C + T| ≤ |w * C0 + (k * C + T)| + 3 / 2 * |w| := by
    have e : k * C + T = (w * C0 + (k * C + T)) - w * C0 := by ring
    have := abs_sub (w * C0 + (k * C + T)) (w * C0)
    rw [← e] at this; linarith only [this, hwC]
  have hu := mul_le_mul_of_nonneg_left hV0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have hu2 := mul_le_mul_of_nonneg_left hkCT (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h := lrn_assemble (s := k * C + T) (εC := |Y| / 2 ^ 53) (Es := 0)
    (ET := |T| / 2 ^ 53 + 1 / 2 ^ 94) (Ew := 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) hη0 hL hY hw hwW hwsW
    hT (by simp) hεC hw2 hq hQ ha hm hy hP
  have h1 : φ * |w| ≤ 22 / 1000 * (φ * (L * |Y|)) := by
    have : |w| ≤ 22 / 1000 * (L * |Y|) := by nlinarith only [hL, hG1, hwW]
    have := mul_le_mul_of_nonneg_left this hφ0; linarith only [this]
  have h94 : (1 : ℝ) / 2 ^ 71 ≤ |Y| / 2 ^ 60 := by
    have : (1 : ℝ) / 2 ^ 71 ≤ 26 / 100 / 2 ^ 60 := by norm_num
    linarith only [this, hG1]
  have hη1 : η ≤ |Y| / 2 ^ 90 := by
    have : (1 : ℝ) / 2 ^ 100 ≤ 26 / 100 / 2 ^ 90 := by norm_num
    linarith only [this, hη, hG1]
  have hw0 := abs_nonneg w
  have hwY : |w| ≤ 2 / 100 * |Y| := by linarith only [hwW, hG1]
  have hwsY : |ws| ≤ 2 / 100 * |Y| := by linarith only [hwsW, hG1]
  have hTY : |T| ≤ 2 * |Y| := by linarith only [hTb, hG1]
  have hww : w * w ≤ 1 / 255 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hφLG : 0 ≤ φ * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
  have hφw : 0 ≤ φ * |w| := mul_nonneg hφ0 hw0
  have hEs' : Es * (1 + 1 / 2 ^ 53) ≤ (1 / 2 ^ 53 * |k * C + T| + |k| / 2 ^ 70 + η) * (1 + 1 / 2 ^ 53) :=
    mul_le_mul_of_nonneg_right hEs (by norm_num)
  linarith only [h, hu, hu2, hEs', hM, hEw, h1, h94, hη1, hww, hwY, hwsY, hTY, hk4, hG1, hφLG, hφw,
    hG0, hw0, hη0]

end Mathri.Log2
