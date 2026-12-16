/-
The error of the kernel of the binary64 `asinh_p26`, `acosh_p26` and `atanh_p26`
(`Mathri.Asinh.F64.P26.Kernel`) on real numbers, with `u = 2^-53`:

* `t26_real`: the tail `fma(w·w, p, w)` within `1.05u·|w| + 4η` of `w·(1 + q1·w + q2·w² + q3·w³)`;
* `k26_real`: the result `RN(s + t)` within `2^-28·|y|` of `y = K·log 2 + log z`.
-/
module

public import Mathri.Log2.Poly
public import Mathri.Log2.F64.P1.Kernel
public import Mathri.Asinh.F64.LnRed
import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log2

set_option exponentiation.threshold 2000

/-- `|a·b|` from bounds. -/
private theorem abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- `|x|` from a rounding of `X` and `|X| ≤ B`. -/
private theorem rnd_le' {u η x X B : ℝ} (hu : u ≤ 1) (h : |x - X| ≤ u * |X| + η)
    (hX : |X| ≤ B) : |x| ≤ 2 * B + η := by
  have h1 := abs_sub_abs_le_abs_sub x X
  have h2 : u * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right hu (abs_nonneg X)
  linarith only [h1, h2, h, hX]

set_option maxHeartbeats 1000000 in
/-- **The tail** `t = RN(w2·p + w)`, `p = RN(w2·a3 + RN(w·a2 + a1))`, `w2 = RN(w·w)`. -/
theorem t26_real {u η w w2 i p t a1 a2 a3 : ℝ} (hu : u = 1 / 2 ^ 53) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2 ^ 1000) (hw : |w| ≤ 1 / 54) (b1 : |a1| ≤ 51 / 100) (b2 : |a2| ≤ 35 / 100)
    (b3 : |a3| ≤ 26 / 100) (ew2 : |w2 - w * w| ≤ u * |w * w| + η)
    (ei : |i - (w * a2 + a1)| ≤ u * |w * a2 + a1| + η)
    (ep : |p - (w2 * a3 + i)| ≤ u * |w2 * a3 + i| + η)
    (et : |t - (w2 * p + w)| ≤ u * |w2 * p + w| + η) :
    |t - w * hornR [1, a1, a2, a3] w| ≤ 105 / 100 * u * |w| + 4 * η ∧
      |t| ≤ 11 / 10 * |w| + 4 * η := by
  subst hu
  have hw0 := abs_nonneg w
  simp only [hornR]
  -- `w·w`
  have bww : |w * w| ≤ |w| * (1 / 54) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw hw0
  have bww' : |w * w| ≤ 1 / 54 * (1 / 54) := abs_mul_le' hw hw
  have bw2 : |w2| ≤ 2 * (1 / 54 * (1 / 54)) + η := rnd_le' (by norm_num) ew2 bww'
  -- `i`
  have bia : |w * a2 + a1| ≤ 1 / 54 * (35 / 100) + 51 / 100 := by
    have := abs_add_le (w * a2) a1
    have h2 := abs_mul_le' hw b2
    linarith only [this, h2, b1]
  have ei' : |i - (w * a2 + a1)| ≤ 1 / 2 ^ 53 * (1 / 54 * (35 / 100) + 51 / 100) + η := by
    have := mul_le_mul_of_nonneg_left bia (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [ei, this]
  have bi : |i| ≤ 53 / 100 := by
    have := abs_sub_abs_le_abs_sub i (w * a2 + a1); linarith only [this, ei', bia, hη]
  -- `p` against `Pq = a1 + w·(a2 + w·a3)`
  have bpa : |w2 * a3 + i| ≤ (2 * (1 / 54 * (1 / 54)) + η) * (26 / 100) + 53 / 100 := by
    have := abs_add_le (w2 * a3) i
    have h2 := abs_mul_le' bw2 b3
    linarith only [this, h2, bi]
  have ep' : |p - (w2 * a3 + i)| ≤
      1 / 2 ^ 53 * ((2 * (1 / 54 * (1 / 54)) + η) * (26 / 100) + 53 / 100) + η := by
    have := mul_le_mul_of_nonneg_left bpa (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [ep, this]
  have ew2' : |w2 - w * w| ≤ 1 / 2 ^ 53 * (1 / 54 * (1 / 54)) + η := by
    have := mul_le_mul_of_nonneg_left bww' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [ew2, this]
  have eP : |p - (a1 + w * (a2 + w * (a3 + w * 0)))| ≤ 107 / 100 * (1 / 2 ^ 53) + 3 * η := by
    have e1 : p - (a1 + w * (a2 + w * (a3 + w * 0))) =
        (p - (w2 * a3 + i)) + (w2 - w * w) * a3 + (i - (w * a2 + a1)) := by ring
    rw [e1]
    have h1 := abs_add_three (p - (w2 * a3 + i)) ((w2 - w * w) * a3) (i - (w * a2 + a1))
    have h2 := abs_mul_le' ew2' b3
    nlinarith only [h1, h2, ep', ei', hη, hη0]
  have bPq : |a1 + w * (a2 + w * (a3 + w * 0))| ≤ 52 / 100 := by
    have e1 : a1 + w * (a2 + w * (a3 + w * 0)) = (w * a2 + a1) + (w * w) * a3 := by ring
    rw [e1]
    have := abs_add_le (w * a2 + a1) ((w * w) * a3)
    have h2 := abs_mul_le' bww' b3
    linarith only [this, h2, bia]
  have bp : |p| ≤ 53 / 100 := by
    have := abs_sub_abs_le_abs_sub p (a1 + w * (a2 + w * (a3 + w * 0)))
    linarith only [this, eP, bPq, hη]
  -- `w2·p` against `w²·Pq`
  have eM : |w2 * p - w * w * (a1 + w * (a2 + w * (a3 + w * 0)))| ≤
      |w| * (1 / 54) * (1 / 2 ^ 53 * (53 / 100) + 107 / 100 * (1 / 2 ^ 53)) + η := by
    have e1 : w2 * p - w * w * (a1 + w * (a2 + w * (a3 + w * 0))) =
        (w2 - w * w) * p + (w * w) * (p - (a1 + w * (a2 + w * (a3 + w * 0)))) := by ring
    rw [e1]
    have h1 := abs_add_le ((w2 - w * w) * p) ((w * w) * (p - (a1 + w * (a2 + w * (a3 + w * 0)))))
    have ew2w : |w2 - w * w| ≤ 1 / 2 ^ 53 * (|w| * (1 / 54)) + η := by
      have := mul_le_mul_of_nonneg_left bww (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [ew2, this]
    have h2 := abs_mul_le' ew2w bp
    have h3 := abs_mul_le' bww eP
    have h4 : |w| * (1 / 54) * (3 * η) ≤ η / 10 := by
      have : |w| * (1 / 54) ≤ 1 / 54 * (1 / 54) := mul_le_mul_of_nonneg_right hw (by norm_num)
      nlinarith only [this, hη0, hw0]
    nlinarith only [h1, h2, h3, h4, hη0]
  -- `t`
  have bM : |w2 * p + w| ≤ |w| * (1 + 1 / 50) + 2 * η := by
    have e1 : w2 * p + w = (w2 * p - w * w * (a1 + w * (a2 + w * (a3 + w * 0)))) +
        (w * w) * (a1 + w * (a2 + w * (a3 + w * 0))) + w := by ring
    rw [e1]
    have h1 := abs_add_three (w2 * p - w * w * (a1 + w * (a2 + w * (a3 + w * 0))))
      ((w * w) * (a1 + w * (a2 + w * (a3 + w * 0)))) w
    have h2 := abs_mul_le' bww bPq
    linarith only [h1, h2, eM, hw0, hη0]
  have et' : |t - (w2 * p + w)| ≤ 1 / 2 ^ 53 * (|w| * (1 + 1 / 50) + 2 * η) + η := by
    have := mul_le_mul_of_nonneg_left bM (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [et, this]
  have hT : |t - w * (1 + w * (a1 + w * (a2 + w * (a3 + w * 0))))| ≤
      105 / 100 * (1 / 2 ^ 53) * |w| + 4 * η := by
    have e1 : t - w * (1 + w * (a1 + w * (a2 + w * (a3 + w * 0)))) =
        (t - (w2 * p + w)) + (w2 * p - w * w * (a1 + w * (a2 + w * (a3 + w * 0)))) := by ring
    rw [e1]
    have h1 := abs_add_le (t - (w2 * p + w)) (w2 * p - w * w * (a1 + w * (a2 + w * (a3 + w * 0))))
    nlinarith only [h1, et', eM, hη0, hw0]
  refine ⟨hT, ?_⟩
  have := abs_sub_abs_le_abs_sub t (w2 * p + w)
  nlinarith only [this, et', bM, hη0, hw0, hη]


set_option maxHeartbeats 1000000 in
/-- **The kernel** on real numbers: `res = RN(s + t)`, `s = K·CH + Lh` exact, against
`Y = K·log 2 + log z`, within `|Y|/2^28`. -/
theorem k26_real {K : ℤ} {z r ws w S t res ch cl lh ll P0 φ Y : ℝ} (hz0 : 0 < z) (hr0 : 0 < r)
    (hlzb : |Real.log z| ≤ 43 / 100) (hwb : |w| ≤ 1 / 54)
    (hwsb : |ws| ≤ 1 / 54) (ew : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 1075)
    (hwsd : ws = z * r - 1)
    (hfar : r ≠ 1 → |ws| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z))
    (hone : r = 1 → lh = 0 ∧ ll = 0 ∧ w = ws)
    (hcl : |cl| ≤ 1 / 2 ^ 40) (hCL : |ch + cl - Real.log 2| ≤ 1 / 2 ^ 95)
    (hll : |ll| ≤ 1 / 2 ^ 43) (hlam : |lh + ll - -Real.log r| ≤ 1 / 2 ^ 94)
    (hS : S = K * ch + lh) (hYd : Y = K * Real.log 2 + Real.log z) (hY28 : 1 / 2 ^ 28 ≤ |Y|)
    (hφ1 : φ ≤ 31 / 10 / 2 ^ 30) (hφ : |w * P0 - Real.log (1 + w)| ≤ φ * |w|)
    (et : |t - w * P0| ≤ 105 / 100 * (1 / 2 ^ 53) * |w| + 4 * (1 / 2 ^ 1075))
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
    · obtain ⟨hG71, hGK, hwG, hwsG⟩ := ln_far hz0 hlzb hwb hwsb ew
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
      have hD' : |Real.log (1 + w) - Real.log (1 + ws)| ≤
          (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 1075) * (54 / 53) := by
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
