/-
The error of the kernel of the FMA-free binary64 `asinh_p26`, `acosh_p26` and `atanh_p26`
(`Mathri.Asinh.ln26N`) on real numbers, with `u = 2^-53`, as `Mathri.Asinh.F64.P26.Err` with each
FMA a product and a sum:

* `t26n_real`: the tail `w²·p + w` within `2u·|w| + 8η` of `w·(1 + q1·w + q2·w² + q3·w³)`;
* `k26n_real`: the result `RN(s + t)` within `2^-28·|y|` of `y = K·log 2 + log z`, with `w` within
  `2u` of `w*` (exact where `R = 1`).
-/
module

public import Mathri.Log2.Poly
public import Mathri.Asinh.F64.LnRed
import Mathri.Log2.P1.Err
import Mathri.Asinh.F64.NoFma.LnRed

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log2

set_option exponentiation.threshold 2000

/-- `|a·b|` from bounds. -/
private theorem abs_mul_leN {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- `|x| ≤ |X| + E` from `|x - X| ≤ E`. -/
private theorem abs_le_ofN {x X E : ℝ} (h : |x - X| ≤ E) : |x| ≤ |X| + E := by
  have := abs_sub_abs_le_abs_sub x X; linarith only [this, h]

set_option maxHeartbeats 2000000 in
/-- **The tail** `t = RN(m3 + w)`, `m3 = RN(w2·p)`, `p = RN(m2 + i)`, `m2 = RN(w2·a3)`,
`i = RN(m1 + a1)`, `m1 = RN(w·a2)`, `w2 = RN(w·w)`. -/
theorem t26n_real {w w2 m1 i m2 p m3 t a1 a2 a3 : ℝ} (hw : |w| ≤ 1 / 54)
    (b1 : |a1| ≤ 51 / 100) (b2 : |a2| ≤ 35 / 100) (b3 : |a3| ≤ 26 / 100)
    (ew2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + 1 / 2 ^ 1075)
    (em1 : |m1 - w * a2| ≤ 1 / 2 ^ 53 * |w * a2| + 1 / 2 ^ 1075)
    (ei : |i - (m1 + a1)| ≤ 1 / 2 ^ 53 * |m1 + a1| + 1 / 2 ^ 1075)
    (em2 : |m2 - w2 * a3| ≤ 1 / 2 ^ 53 * |w2 * a3| + 1 / 2 ^ 1075)
    (ep : |p - (m2 + i)| ≤ 1 / 2 ^ 53 * |m2 + i| + 1 / 2 ^ 1075)
    (em3 : |m3 - w2 * p| ≤ 1 / 2 ^ 53 * |w2 * p| + 1 / 2 ^ 1075)
    (et : |t - (m3 + w)| ≤ 1 / 2 ^ 53 * |m3 + w| + 1 / 2 ^ 1075) :
    |t - w * hornR [1, a1, a2, a3] w| ≤ 2 / 2 ^ 53 * |w| + 8 / 2 ^ 1075 ∧
      |t| ≤ 11 / 10 * |w| + 8 / 2 ^ 1075 := by
  have hη0 : (0 : ℝ) ≤ (1 / 2 ^ 1075) := by norm_num
  have hη : ((1 / 2 ^ 1075) : ℝ) ≤ 1 / 2 ^ 1000 := by norm_num
  have hu0 : (0 : ℝ) ≤ (1 / 2 ^ 53) := by norm_num
  have hu : ((1 / 2 ^ 53) : ℝ) ≤ 1 / 2 ^ 50 := by norm_num
  have hw0 := abs_nonneg w
  simp only [hornR]
  -- `w·w`, `w2`
  have bww : |w * w| ≤ |w| * (1 / 54) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw hw0
  have bww' : |w * w| ≤ 1 / 54 * (1 / 54) := abs_mul_leN hw hw
  have ew2w : |w2 - w * w| ≤ (1 / 2 ^ 53) * (|w| * (1 / 54)) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bww hu0; linarith only [ew2, this]
  have ew2a : |w2 - w * w| ≤ (1 / 2 ^ 53) * (1 / 54 * (1 / 54)) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bww' hu0; linarith only [ew2, this]
  have bw2 : |w2| ≤ 1 / 2900 := by
    have := abs_le_ofN ew2a; nlinarith only [this, bww', hu, hη, hu0]
  have bw2w : |w2| ≤ |w| / 50 + (1 / 2 ^ 1075) := by
    have := abs_le_ofN ew2w
    have h2 : (1 / 2 ^ 53) * (|w| * (1 / 54)) ≤ 1 / 2 ^ 50 * (|w| * (1 / 54)) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    linarith only [this, bww, h2, hw0]
  -- `m1`, `i`
  have bwa2 : |w * a2| ≤ 1 / 54 * (35 / 100) := abs_mul_leN hw b2
  have em1' : |m1 - w * a2| ≤ (1 / 2 ^ 53) * (1 / 54 * (35 / 100)) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bwa2 hu0; linarith only [em1, this]
  have bm1 : |m1| ≤ 66 / 10000 := by
    have := abs_le_ofN em1'; nlinarith only [this, bwa2, hu, hη, hu0]
  have bma : |m1 + a1| ≤ 52 / 100 := by
    have := abs_add_le m1 a1; linarith only [this, bm1, b1]
  have ei' : |i - (m1 + a1)| ≤ (1 / 2 ^ 53) * (52 / 100) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bma hu0; linarith only [ei, this]
  have bi : |i| ≤ 53 / 100 := by
    have := abs_le_ofN ei'; nlinarith only [this, bma, hu, hη, hu0]
  -- `m2`, `p`
  have bwa3 : |w2 * a3| ≤ 1 / 2900 * (26 / 100) := abs_mul_leN bw2 b3
  have em2' : |m2 - w2 * a3| ≤ (1 / 2 ^ 53) * (1 / 2900 * (26 / 100)) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bwa3 hu0; linarith only [em2, this]
  have bm2 : |m2| ≤ 1 / 10000 := by
    have := abs_le_ofN em2'; nlinarith only [this, bwa3, hu, hη, hu0]
  have bmi : |m2 + i| ≤ 54 / 100 := by
    have := abs_add_le m2 i; linarith only [this, bm2, bi]
  have ep' : |p - (m2 + i)| ≤ (1 / 2 ^ 53) * (54 / 100) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bmi hu0; linarith only [ep, this]
  -- `p` against `P = a1 + w·(a2 + w·a3)`
  set P := a1 + w * (a2 + w * (a3 + w * 0)) with hPd
  have hwwa : |(w2 - w * w) * a3| ≤ ((1 / 2 ^ 53) * (1 / 54 * (1 / 54)) + (1 / 2 ^ 1075)) * (26 / 100) :=
    abs_mul_leN ew2a b3
  have eP : |p - P| ≤ 11 / 10 * (1 / 2 ^ 53) + 6 * (1 / 2 ^ 1075) := by
    have e1 : p - P = (p - (m2 + i)) + (m2 - w2 * a3) + (w2 - w * w) * a3 +
        (i - (m1 + a1)) + (m1 - w * a2) := by rw [hPd]; ring
    rw [e1]
    have h1 := abs_add_le ((p - (m2 + i)) + (m2 - w2 * a3) + (w2 - w * w) * a3 +
      (i - (m1 + a1))) (m1 - w * a2)
    have h2 := abs_add_le ((p - (m2 + i)) + (m2 - w2 * a3) + (w2 - w * w) * a3) (i - (m1 + a1))
    have h3 := abs_add_three (p - (m2 + i)) (m2 - w2 * a3) ((w2 - w * w) * a3)
    linarith only [h1, h2, h3, ep', em2', hwwa, ei', em1', hu0, hη0]
  have bP : |P| ≤ 52 / 100 := by
    have e1 : P = (w * a2 + a1) + (w * w) * a3 := by rw [hPd]; ring
    rw [e1]
    have h1 := abs_add_le (w * a2 + a1) ((w * w) * a3)
    have h2 := abs_add_le (w * a2) a1
    have h3 := abs_mul_leN bww' b3
    linarith only [h1, h2, h3, bwa2, b1]
  have bp : |p| ≤ 53 / 100 := by
    have := abs_le_ofN eP; nlinarith only [this, bP, hu, hη, hu0, hη0]
  -- `m3` against `w²·P`
  have bw2p : |w2 * p| ≤ (|w| / 50 + (1 / 2 ^ 1075)) * (53 / 100) := abs_mul_leN bw2w bp
  have em3' : |m3 - w2 * p| ≤ (1 / 2 ^ 53) * ((|w| / 50 + (1 / 2 ^ 1075)) * (53 / 100)) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bw2p hu0; linarith only [em3, this]
  have eM : |m3 - w * w * P| ≤ (1 / 2 ^ 53) * |w| / 10 + 4 * (1 / 2 ^ 1075) := by
    have e1 : m3 - w * w * P = (m3 - w2 * p) + (w2 - w * w) * p + (w * w) * (p - P) := by ring
    rw [e1]
    have h1 := abs_add_three (m3 - w2 * p) ((w2 - w * w) * p) ((w * w) * (p - P))
    have h2 := abs_mul_leN ew2w bp
    have h3 := abs_mul_leN bww eP
    have k1 : (1 / 2 ^ 53) * ((|w| / 50 + (1 / 2 ^ 1075)) * (53 / 100)) ≤ (1 / 2 ^ 53) * |w| / 50 + (1 / 2 ^ 1075) / 100 := by
      have : (1 / 2 ^ 53) * (1 / 2 ^ 1075) ≤ (1 / 2 ^ 1075) := by norm_num
      nlinarith only [this, hu0, hw0]
    have k2 : ((1 / 2 ^ 53) * (|w| * (1 / 54)) + (1 / 2 ^ 1075)) * (53 / 100) ≤ (1 / 2 ^ 53) * |w| / 50 + (1 / 2 ^ 1075) := by
      nlinarith only [hu0, hw0, hη0]
    have k3 : |w| * (1 / 54) * (11 / 10 * (1 / 2 ^ 53) + 6 * (1 / 2 ^ 1075)) ≤ (1 / 2 ^ 53) * |w| / 40 + (1 / 2 ^ 1075) := by
      have : |w| * (1 / 2 ^ 1075) ≤ (1 / 2 ^ 1075) / 54 := by nlinarith only [hw, hη0, hw0]
      nlinarith only [this, hu0, hw0]
    linarith only [h1, em3', h2, h3, k1, k2, k3]
  have bm3 : |m3| ≤ |w| / 100 + 4 * (1 / 2 ^ 1075) := by
    have := abs_le_ofN eM
    have h2 : |w * w * P| ≤ |w| * (1 / 54) * (52 / 100) := abs_mul_leN bww bP
    have h3 : (1 / 2 ^ 53) * |w| / 10 ≤ |w| / 2 ^ 50 := by nlinarith only [hu, hw0]
    linarith only [this, h2, h3, hw0]
  -- `t`
  have bmw : |m3 + w| ≤ 101 / 100 * |w| + 4 * (1 / 2 ^ 1075) := by
    have := abs_add_le m3 w; linarith only [this, bm3]
  have et' : |t - (m3 + w)| ≤ (1 / 2 ^ 53) * (101 / 100 * |w| + 4 * (1 / 2 ^ 1075)) + (1 / 2 ^ 1075) := by
    have := mul_le_mul_of_nonneg_left bmw hu0; linarith only [et, this]
  have k4 : (1 / 2 ^ 53) * (101 / 100 * |w| + 4 * (1 / 2 ^ 1075)) ≤ 102 / 100 * (1 / 2 ^ 53) * |w| + (1 / 2 ^ 1075) := by
    have : (1 / 2 ^ 53) * (1 / 2 ^ 1075) ≤ (1 / 2 ^ 1075) / 4 := by norm_num
    nlinarith only [this, hu0, hw0]
  have hT : |t - w * (1 + w * P)| ≤ 2 * (1 / 2 ^ 53) * |w| + 8 * (1 / 2 ^ 1075) := by
    have e1 : t - w * (1 + w * P) = (t - (m3 + w)) + (m3 - w * w * P) := by ring
    rw [e1]
    have := abs_add_le (t - (m3 + w)) (m3 - w * w * P)
    nlinarith only [this, et', eM, k4, hu0, hw0, hη0]
  constructor
  · linarith only [hT]
  · have := abs_le_ofN et'
    have h2 : 102 / 100 * (1 / 2 ^ 53) * |w| ≤ |w| / 2 ^ 49 := by nlinarith only [hu, hw0]
    linarith only [this, bmw, k4, h2, hw0]

set_option maxHeartbeats 1000000 in
/-- **The kernel** on real numbers: `res = RN(s + t)`, `s = K·CH + Lh` exact, against
`Y = K·log 2 + log z`, within `|Y|/2^28`, with `w` within `2u` of `w*` (and equal to it where
`R = 1`) and the tail within `2u·|w| + 8η`. -/
theorem k26n_real {K : ℤ} {z r ws w S t res ch cl lh ll P0 φ Y : ℝ} (hz0 : 0 < z) (hr0 : 0 < r)
    (hlzb : |Real.log z| ≤ 43 / 100) (hwb : |w| ≤ 1 / 54)
    (hwsb : |ws| ≤ 1 / 54) (ew : |w - ws| ≤ 2 / 2 ^ 53)
    (hwsd : ws = z * r - 1)
    (hfar : r ≠ 1 → |ws| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z))
    (hone : r = 1 → lh = 0 ∧ ll = 0 ∧ w = ws)
    (hcl : |cl| ≤ 1 / 2 ^ 40) (hCL : |ch + cl - Real.log 2| ≤ 1 / 2 ^ 95)
    (hll : |ll| ≤ 1 / 2 ^ 43) (hlam : |lh + ll - -Real.log r| ≤ 1 / 2 ^ 94)
    (hS : S = K * ch + lh) (hYd : Y = K * Real.log 2 + Real.log z) (hY28 : 1 / 2 ^ 28 ≤ |Y|)
    (hφ1 : φ ≤ 31 / 10 / 2 ^ 30) (hφ : |w * P0 - Real.log (1 + w)| ≤ φ * |w|)
    (et : |t - w * P0| ≤ 2 / 2 ^ 53 * |w| + 8 / 2 ^ 1075)
    (er : |res - (S + t)| ≤ 1 / 2 ^ 53 * |S + t| + 1 / 2 ^ 1075) :
    |res - Y| ≤ |Y| / 2 ^ 28 := by
  have hY0 := abs_nonneg Y
  have hw0 := abs_nonneg w
  have hws0 := abs_nonneg ws
  have hK0 := abs_nonneg (K : ℝ)
  have hC : |w * P0 - Real.log (1 + w)| ≤ 31 / 10 / 2 ^ 30 * |w| :=
    hφ.trans (mul_le_mul_of_nonneg_right hφ1 hw0)
  have hlz : Real.log z = -Real.log r + Real.log (1 + ws) := by
    rw [show 1 + ws = z * r by rw [hwsd]; ring, Real.log_mul hz0.ne' hr0.ne']; ring
  have hD : |Real.log (1 + w) - Real.log (1 + ws)| ≤ |w - ws| / (1 - 1 / 54) :=
    log_one_add_sub hwb hwsb (by norm_num)
  have hA : |S - (K * Real.log 2 - Real.log r)| ≤
      |(K : ℝ)| / 2 ^ 95 + |(K : ℝ)| / 2 ^ 40 + 1 / 2 ^ 94 + 1 / 2 ^ 43 := by
    have e1 : S - (K * Real.log 2 - Real.log r) =
        K * (ch + cl - Real.log 2) - K * cl + (lh + ll - -Real.log r) - ll := by rw [hS]; ring
    rw [e1]
    have h1 := abs_add_le (K * (ch + cl - Real.log 2) - K * cl + (lh + ll - -Real.log r)) (-ll)
    have h2 := abs_add_le (K * (ch + cl - Real.log 2) - K * cl) (lh + ll - -Real.log r)
    have h3 := abs_sub (K * (ch + cl - Real.log 2)) (K * cl)
    rw [abs_neg] at h1
    rw [sub_eq_add_neg _ ll]
    have h4 : |(K : ℝ) * (ch + cl - Real.log 2)| ≤ |(K : ℝ)| * (1 / 2 ^ 95) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hCL hK0
    have h5 : |(K : ℝ) * cl| ≤ |(K : ℝ)| * (1 / 2 ^ 40) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcl hK0
    linarith only [h1, h2, h3, h4, h5, hlam, hll]
  -- the sum before its rounding
  have hE : |S + t - Y| ≤ 33 / 10 / 2 ^ 30 * |Y| := by
    by_cases hsp : K = 0 ∧ r = 1
    · obtain ⟨hK, hr1⟩ := hsp
      obtain ⟨hlh0, hll0, hww⟩ := hone hr1
      have hK' : (K : ℝ) = 0 := by rw [hK]; norm_num
      have hS0 : S = 0 := by rw [hS, hK', hlh0]; ring
      have hYw : Y = Real.log (1 + w) := by
        rw [hYd, hK', hlz, hr1, Real.log_one, hww]; ring
      have hwY : 54 / 55 * |w| ≤ |Y| := by rw [hYw]; exact abs_log_one_add_ge hwb
      have e1 : S + t - Y = (t - w * P0) + (w * P0 - Real.log (1 + w)) := by rw [hS0, hYw]; ring
      rw [e1]
      have h1 := abs_add_le (t - w * P0) (w * P0 - Real.log (1 + w))
      linarith only [h1, et, hC, hwY, hY28]
    · obtain ⟨hG71, hGK, hwG, hwsG⟩ := ln_farN (K := K) hz0 hlzb hwb hwsb ew
        (fun hK => hfar (fun hr => hsp ⟨hK, hr⟩))
      rw [← hYd] at hG71 hGK hwG hwsG
      have e1 : S + t - Y = (S - (K * Real.log 2 - Real.log r)) + (t - w * P0) +
          (w * P0 - Real.log (1 + w)) + (Real.log (1 + w) - Real.log (1 + ws)) := by
        rw [hYd, hlz]; ring
      rw [e1]
      have h1 := abs_add_le ((S - (K * Real.log 2 - Real.log r)) + (t - w * P0) +
          (w * P0 - Real.log (1 + w))) (Real.log (1 + w) - Real.log (1 + ws))
      have h2 := abs_add_three (S - (K * Real.log 2 - Real.log r)) (t - w * P0)
          (w * P0 - Real.log (1 + w))
      have hD' : |Real.log (1 + w) - Real.log (1 + ws)| ≤ 2 / 2 ^ 53 * (54 / 53) := by
        have : |w - ws| / (1 - 1 / 54) = |w - ws| * (54 / 53) := by norm_num [div_eq_mul_inv]
        rw [this] at hD
        exact hD.trans (mul_le_mul_of_nonneg_right ew (by norm_num))
      linarith only [h1, h2, hA, et, hC, hD', hG71, hGK, hwG, hwsG]
  have h1 := abs_sub_abs_le_abs_sub (S + t) Y
  have e1 : res - Y = (res - (S + t)) + (S + t - Y) := by ring
  rw [e1]
  have h2 := abs_add_le (res - (S + t)) (S + t - Y)
  have h3 : 1 / 2 ^ 53 * |S + t| ≤ 1 / 2 ^ 53 * (|Y| + 33 / 10 / 2 ^ 30 * |Y|) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, hE]) (by norm_num)
  linarith only [h2, er, hE, h3, hY28]

end Mathri.Asinh
