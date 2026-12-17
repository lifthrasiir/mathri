/-
The error analyses of `mathri_exp2m1_p0` (binary64, round-to-nearest) on real numbers. Each gives
the value `z` before the last rounding within `2^-54·|2^x - 1|` of `2^x - 1`, so that its rounding
is faithful (`Mathri.F64.faithful`, `ulp v ≥ 2^-53·|v|`):

* `super_real`: `x·C1` for `|x| ≤ 2^-60`, `C1` within `2^-55` of `log 2`;
* `tiny64_real`: `xh·C1H + t` for `2^-60 ≤ |x| ≤ 1/128`, `t ≈ xl·C1H + m1`, from the binary32
  tiny path's core (`Mathri.Exp2m1.tiny_core`, `d·C1H + m1` within `2^-56·|2^x - 1|`);
* `main64_real`: `h + s`, `h + e = T - 1` exactly, `s ≈ e + f`, for `1/128 ≤ |x|`, `x ≤ 60`,
  from the kernel of `exp2` (`th + fl` within `44·2^-69` of `2^(x - ie)`, `T = th·2^ie`,
  `f ≈ fl·2^ie`);
* `big64_real`: `(th + fl)·2^ie` for `x ≥ 60`, where `-1` is below `2^-60·2^x`.
-/
module

public import Mathri.Exp2m1.Real

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.Real

set_option exponentiation.threshold 2000

private theorem L64 : 6931 / 10000 ≤ Real.log 2 ∧ Real.log 2 ≤ 6932 / 10000 := by
  obtain ⟨h1, h2⟩ := ln2_mem
  constructor
  · refine le_trans ?_ h1; unfold ln2Lo; norm_num
  · refine h2.trans ?_; unfold ln2Hi; norm_num

/-- **Below `2^-60`**: `x·c` within `2^-54·|2^x - 1|` of `2^x - 1`, for `c` within `2^-55` of
`log 2`. -/
theorem super_real {x c : ℝ} (hx : |x| ≤ 1 / 2 ^ 60) (hc : |c - Real.log 2| ≤ 1 / 2 ^ 55) :
    |x * c - ((2 : ℝ) ^ x - 1)| ≤ |(2 : ℝ) ^ x - 1| / 2 ^ 54 := by
  obtain ⟨l1, l2⟩ := L64
  set L := Real.log 2
  set t := x * L with ht
  have hx0 := abs_nonneg x
  have hta : |t| = |x| * L := by rw [ht, abs_mul, abs_of_pos (by linarith only [l1] : (0 : ℝ) < L)]
  have ht1 : |t| ≤ 1 / 2 ^ 60 := by
    rw [hta]; have := mul_le_mul hx l2 (by linarith only [l1]) (by norm_num); linarith only [this]
  have h := Real.abs_exp_sub_one_sub_id_le (ht1.trans (by norm_num))
  rw [two_rpow_eq, ← ht]
  have htt : t ^ 2 ≤ |t| * (1 / 2 ^ 60) := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left ht1 (abs_nonneg t)
  -- |exp t - 1| ≥ |t|·(1 - 2^-60)
  have hF : |t| * (1 - 1 / 2 ^ 60) ≤ |Real.exp t - 1| := by
    have := abs_sub_abs_le_abs_sub t (Real.exp t - 1)
    rw [show t - (Real.exp t - 1) = -(Real.exp t - 1 - t) by ring, abs_neg] at this
    linarith only [this, h, htt]
  have hxc : |x * c - t| ≤ |x| * (1 / 2 ^ 55) := by
    rw [ht, ← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hc hx0
  have hxL : |x| ≤ |t| * (10000 / 6931) := by
    rw [hta]
    have : |x| * 1 ≤ |x| * (L * (10000 / 6931)) :=
      mul_le_mul_of_nonneg_left (by linarith only [l1]) hx0
    linarith only [this]
  have e : x * c - (Real.exp t - 1) = (x * c - t) - (Real.exp t - 1 - t) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have k1 : |x| * (1 / 2 ^ 55) ≤ |t| * (10000 / 6931) * (1 / 2 ^ 55) :=
    mul_le_mul_of_nonneg_right hxL (by norm_num)
  have k2 : |t| * (10000 / 6931) * (1 / 2 ^ 55) + |t| * (1 / 2 ^ 60) ≤
      |t| * (1 - 1 / 2 ^ 60) / 2 ^ 54 := by
    have e2 : |t| * (10000 / 6931) * (1 / 2 ^ 55) + |t| * (1 / 2 ^ 60) =
        |t| * (10000 / 6931 * (1 / 2 ^ 55) + 1 / 2 ^ 60) := by ring
    have e3 : |t| * (1 - 1 / 2 ^ 60) / 2 ^ 54 = |t| * ((1 - 1 / 2 ^ 60) / 2 ^ 54) := by ring
    rw [e2, e3]; exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg t)
  have k3 : |t| * (1 - 1 / 2 ^ 60) / 2 ^ 54 ≤ |Real.exp t - 1| / 2 ^ 54 :=
    div_le_div_of_nonneg_right hF (by norm_num)
  linarith only [hxc, h, htt, k1, k2, k3]

/-- **The tiny path**, `2^-60 ≤ |d| ≤ 1/128`: `xh·c1h + t` within `2^-54·|2^d - 1|` of
`2^d - 1`, from the core `d·c1h + m1` within `2^-56·|2^d - 1|`, `d = xh + xl`,
`|xl| ≤ 2^-24·|d|`, `a1 ≈ xl·c1h` and `t ≈ a1 + m1` (rounded to nearest). -/
theorem tiny64_real {d xh xl c1h m1 a1 t : ℝ} (hd : |d| ≤ 1 / 128) (hd0 : 1 / 2 ^ 60 ≤ |d|)
    (hcore : |d * c1h + m1 - ((2 : ℝ) ^ d - 1)| ≤ 1 / 2 ^ 56 * |(2 : ℝ) ^ d - 1|)
    (hm1 : |m1| ≤ |d| / 2 ^ 5) (hs : xh + xl = d) (hxl : |xl| ≤ |d| / 2 ^ 24)
    (hc1h : |c1h| ≤ 1)
    (ea1 : |a1 - xl * c1h| ≤ |xl * c1h| / 2 ^ 53 + 1 / 2 ^ 200)
    (et : |t - (a1 + m1)| ≤ |a1 + m1| / 2 ^ 53 + 1 / 2 ^ 200) :
    |xh * c1h + t - ((2 : ℝ) ^ d - 1)| ≤ |(2 : ℝ) ^ d - 1| / 2 ^ 54 := by
  set F := (2 : ℝ) ^ d - 1 with hFd
  have hdF : |d| ≤ 3 / 2 * |F| := abs_le_two_rpow_sub_one (hd.trans (by norm_num))
  have hd0' := abs_nonneg d
  have hxc : |xl * c1h| ≤ |d| / 2 ^ 24 := by
    rw [abs_mul]
    have := mul_le_mul hxl hc1h (abs_nonneg _) (by positivity)
    linarith only [this]
  have ha1 : |a1| ≤ |d| / 2 ^ 23 := by
    have := abs_sub_abs_le_abs_sub a1 (xl * c1h)
    have k : 1 / 2 ^ 200 ≤ |d| / 2 ^ 140 := by
      have := div_le_div_of_nonneg_right hd0 (show (0 : ℝ) ≤ 2 ^ 140 by positivity)
      have e : (1 : ℝ) / 2 ^ 60 / 2 ^ 140 = 1 / 2 ^ 200 := by norm_num
      linarith only [this, e]
    have k2 : |xl * c1h| / 2 ^ 53 ≤ |d| / 2 ^ 24 / 2 ^ 53 :=
      div_le_div_of_nonneg_right hxc (by positivity)
    have e : |d| / 2 ^ 24 + |d| / 2 ^ 24 / 2 ^ 53 + |d| / 2 ^ 140 ≤ |d| / 2 ^ 23 := by
      have : |d| / 2 ^ 24 + |d| / 2 ^ 24 / 2 ^ 53 + |d| / 2 ^ 140 =
          |d| * (1 / 2 ^ 24 + 1 / 2 ^ 77 + 1 / 2 ^ 140) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hd0'
    linarith only [this, ea1, hxc, k, k2, e]
  have hsum : |a1 + m1| ≤ |d| / 2 ^ 4 := by
    have := abs_add_le a1 m1
    have e : |d| / 2 ^ 23 + |d| / 2 ^ 5 ≤ |d| / 2 ^ 4 := by
      have : |d| / 2 ^ 23 + |d| / 2 ^ 5 = |d| * (1 / 2 ^ 23 + 1 / 2 ^ 5) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hd0'
    linarith only [this, ha1, hm1, e]
  have hη : 1 / 2 ^ 200 ≤ |F| / 2 ^ 139 := by
    have k : |d| / 2 ^ 140 ≤ 3 / 2 * |F| / 2 ^ 140 := div_le_div_of_nonneg_right hdF (by positivity)
    have k1 : 1 / 2 ^ 200 ≤ |d| / 2 ^ 140 := by
      have := div_le_div_of_nonneg_right hd0 (show (0 : ℝ) ≤ 2 ^ 140 by positivity)
      have e : (1 : ℝ) / 2 ^ 60 / 2 ^ 140 = 1 / 2 ^ 200 := by norm_num
      linarith only [this, e]
    have e : 3 / 2 * |F| / 2 ^ 140 ≤ |F| / 2 ^ 139 := by
      have : 3 / 2 * |F| / 2 ^ 140 = |F| * (3 / 2 / 2 ^ 140) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg F)
    linarith only [k, k1, e]
  -- the two roundings, against |F|
  have r1 : |t - (a1 + m1)| ≤ |F| * (3 / 2 / 2 ^ 57) + |F| / 2 ^ 139 := by
    have k : |a1 + m1| / 2 ^ 53 ≤ |d| / 2 ^ 4 / 2 ^ 53 := div_le_div_of_nonneg_right hsum (by positivity)
    have k2 : |d| / 2 ^ 4 / 2 ^ 53 ≤ 3 / 2 * |F| / 2 ^ 57 := by
      have : |d| / 2 ^ 4 / 2 ^ 53 = |d| / 2 ^ 57 := by ring
      rw [this]; exact div_le_div_of_nonneg_right hdF (by positivity)
    have e : 3 / 2 * |F| / 2 ^ 57 = |F| * (3 / 2 / 2 ^ 57) := by ring
    linarith only [et, k, k2, e, hη]
  have r2 : |a1 - xl * c1h| ≤ |F| * (3 / 2 / 2 ^ 77) + |F| / 2 ^ 139 := by
    have k : |xl * c1h| / 2 ^ 53 ≤ |d| / 2 ^ 24 / 2 ^ 53 := div_le_div_of_nonneg_right hxc (by positivity)
    have k2 : |d| / 2 ^ 24 / 2 ^ 53 ≤ 3 / 2 * |F| / 2 ^ 77 := by
      have : |d| / 2 ^ 24 / 2 ^ 53 = |d| / 2 ^ 77 := by ring
      rw [this]; exact div_le_div_of_nonneg_right hdF (by positivity)
    have e : 3 / 2 * |F| / 2 ^ 77 = |F| * (3 / 2 / 2 ^ 77) := by ring
    linarith only [ea1, k, k2, e, hη]
  have e : xh * c1h + t - F =
      (d * c1h + m1 - F) + (t - (a1 + m1)) + (a1 - xl * c1h) := by rw [← hs]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hcore r1)) r2) |>.trans ?_
  have : 1 / 2 ^ 56 * |F| + (|F| * (3 / 2 / 2 ^ 57) + |F| / 2 ^ 139) +
      (|F| * (3 / 2 / 2 ^ 77) + |F| / 2 ^ 139) =
      |F| * (1 / 2 ^ 56 + 3 / 2 / 2 ^ 57 + 1 / 2 ^ 139 + 3 / 2 / 2 ^ 77 + 1 / 2 ^ 139) := by ring
  rw [this, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg F)

/-- **The main path**, `1/128 ≤ |X|`: `h + s` within `2^-54·|2^X - 1|` of `2^X - 1`, for
`A·G = 2^X` (`A = 2^(X - ie)`, `G = 2^ie`), `th + fl` within `44·2^-69·A` of `A`,
`|fl| ≤ 2^-12·A`, `f ≈ fl·G` (rounded to nearest), `h + e = th·G - 1` exactly with
`|e| ≤ |h + e|/2^53`, and `s ≈ e + f`. -/
theorem main64_real {X A G th fl f h e s : ℝ} (hX : 1 / 128 ≤ |X|) (_hA0 : 0 < A) (hG0 : 0 < G)
    (hAG : A * G = (2 : ℝ) ^ X)
    (hT : |th + fl - A| ≤ 44 / 2 ^ 69 * A) (hfl : |fl| ≤ A / 2 ^ 12)
    (ef : |f - fl * G| ≤ |fl * G| / 2 ^ 53 + 1 / 2 ^ 200)
    (hhe : h + e = th * G - 1) (heh : |e| ≤ |h + e| / 2 ^ 53 + 1 / 2 ^ 200)
    (es : |s - (e + f)| ≤ |e + f| / 2 ^ 53 + 1 / 2 ^ 200) :
    |h + s - ((2 : ℝ) ^ X - 1)| ≤ |(2 : ℝ) ^ X - 1| / 2 ^ 54 := by
  set F := (2 : ℝ) ^ X - 1 with hFd
  set Y := (2 : ℝ) ^ X with hYd
  have hY0 : 0 < Y := two_rpow_pos X
  have hYF : Y ≤ 190 * |F| := two_rpow_le_abs_sub_one hX
  have hF0 := abs_nonneg F
  have hF191 : 1 / 191 ≤ |F| := by
    rcases le_or_gt 1 Y with h1 | h1
    · linarith only [h1, hYF]
    · rw [hFd, abs_of_neg (by linarith only [h1])] at hYF ⊢
      linarith only [hYF]
  -- the products by G
  have hTG : |th * G + fl * G - Y| ≤ 44 / 2 ^ 69 * Y := by
    rw [← hAG, show th * G + fl * G - A * G = (th + fl - A) * G by ring, abs_mul,
      abs_of_pos hG0, show 44 / 2 ^ 69 * (A * G) = 44 / 2 ^ 69 * A * G by ring]
    exact mul_le_mul_of_nonneg_right hT hG0.le
  have hflG : |fl * G| ≤ Y / 2 ^ 12 := by
    rw [← hAG, abs_mul, abs_of_pos hG0, show A * G / 2 ^ 12 = A / 2 ^ 12 * G by ring]
    exact mul_le_mul_of_nonneg_right hfl hG0.le
  have ef' : |f - fl * G| ≤ Y / 2 ^ 65 + 1 / 2 ^ 200 := by
    have := div_le_div_of_nonneg_right hflG (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    have e : Y / 2 ^ 12 / 2 ^ 53 = Y / 2 ^ 65 := by ring
    linarith only [ef, this, e]
  have hf : |f| ≤ Y / 2 ^ 11 + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub f (fl * G)
    have e : Y / 2 ^ 12 + Y / 2 ^ 65 ≤ Y / 2 ^ 11 := by
      have : Y / 2 ^ 12 + Y / 2 ^ 65 = Y * (1 / 2 ^ 12 + 1 / 2 ^ 65) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hY0.le
    linarith only [this, ef', hflG, e]
  -- h and e
  have hthG : |th * G - 1| ≤ |F| + Y / 2 ^ 11 := by
    have e1 : th * G - 1 = F + (th * G + fl * G - Y) - fl * G := by rw [hFd]; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    have e : 44 / 2 ^ 69 * Y + Y / 2 ^ 12 ≤ Y / 2 ^ 11 := by
      have : 44 / 2 ^ 69 * Y + Y / 2 ^ 12 = Y * (44 / 2 ^ 69 + 1 / 2 ^ 12) := by ring
      rw [this, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hY0.le
    linarith only [hTG, hflG, e]
  have hh : |h + e| ≤ 2 * (|F| + Y / 2 ^ 11) + 1 := by
    rw [hhe]; linarith only [hthG, abs_nonneg F, hY0]
  have he : |e| ≤ (2 * (|F| + Y / 2 ^ 11) + 1) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := div_le_div_of_nonneg_right hh (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    linarith only [heh, this]
  have hs : |s - (e + f)| ≤ ((2 * (|F| + Y / 2 ^ 11) + 1) / 2 ^ 53 + 1 / 2 ^ 200 +
      (Y / 2 ^ 11 + 1 / 2 ^ 200)) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have k := (abs_add_le e f).trans (add_le_add he hf)
    have := div_le_div_of_nonneg_right k (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    linarith only [es, this]
  have e1 : h + s - F = (th * G + fl * G - Y) + (f - fl * G) + (s - (e + f)) := by
    rw [hFd]; linarith only [hhe]
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hTG ef')) hs)
    |>.trans ?_
  -- everything against |F|
  have hY : Y * (2 / 2 ^ 63) ≤ |F| * (190 * (2 / 2 ^ 63)) := by
    have := mul_le_mul_of_nonneg_right hYF (show (0 : ℝ) ≤ 2 / 2 ^ 63 by positivity)
    linarith only [this]
  have hc : (1 : ℝ) ≤ |F| * 191 := by linarith only [hF191]
  have e2 : 44 / 2 ^ 69 * Y + (Y / 2 ^ 65 + 1 / 2 ^ 200) +
      (((2 * (|F| + Y / 2 ^ 11) + 1) / 2 ^ 53 + 1 / 2 ^ 200 + (Y / 2 ^ 11 + 1 / 2 ^ 200)) / 2 ^ 53 +
        1 / 2 ^ 200) =
      Y * (44 / 2 ^ 69 + 1 / 2 ^ 65 + 2 / 2 ^ 117 + 1 / 2 ^ 64) + |F| * (2 / 2 ^ 106) +
        1 * (1 / 2 ^ 106 + 1 / 2 ^ 200 + 2 / 2 ^ 253 + 1 / 2 ^ 200) := by ring
  rw [e2]
  have k1 : Y * (44 / 2 ^ 69 + 1 / 2 ^ 65 + 2 / 2 ^ 117 + 1 / 2 ^ 64) ≤ Y * (2 / 2 ^ 63) :=
    mul_le_mul_of_nonneg_left (by norm_num) hY0.le
  have k2 : 1 * (1 / 2 ^ 106 + 1 / 2 ^ 200 + 2 / 2 ^ 253 + 1 / 2 ^ 200) ≤
      |F| * 191 * (1 / 2 ^ 106 + 1 / 2 ^ 200 + 2 / 2 ^ 253 + 1 / 2 ^ 200) :=
    mul_le_mul_of_nonneg_right hc (by norm_num)
  have e3 : |F| * (190 * (2 / 2 ^ 63)) + |F| * (2 / 2 ^ 106) +
      |F| * 191 * (1 / 2 ^ 106 + 1 / 2 ^ 200 + 2 / 2 ^ 253 + 1 / 2 ^ 200) =
      |F| * (190 * (2 / 2 ^ 63) + 2 / 2 ^ 106 +
        191 * (1 / 2 ^ 106 + 1 / 2 ^ 200 + 2 / 2 ^ 253 + 1 / 2 ^ 200)) := by ring
  have k3 : |F| * (190 * (2 / 2 ^ 63) + 2 / 2 ^ 106 +
      191 * (1 / 2 ^ 106 + 1 / 2 ^ 200 + 2 / 2 ^ 253 + 1 / 2 ^ 200)) ≤ |F| / 2 ^ 54 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) hF0
  linarith only [k1, k2, hY, e3, k3]

/-- **From `60` up**: `(th + fl)·G` within `2^-54·|2^X - 1|` of `2^X - 1`, for `A·G = 2^X`,
`th + fl` within `44·2^-69·A` of `A`. -/
theorem big64_real {X A G th fl : ℝ} (hX : 60 ≤ X) (hG0 : 0 < G)
    (hAG : A * G = (2 : ℝ) ^ X) (hT : |th + fl - A| ≤ 44 / 2 ^ 69 * A) :
    |(th + fl) * G - ((2 : ℝ) ^ X - 1)| ≤ |(2 : ℝ) ^ X - 1| / 2 ^ 54 := by
  set Y := (2 : ℝ) ^ X with hYd
  have hY60 : (2 : ℝ) ^ 60 ≤ Y := by
    have := two_rpow_le hX
    rwa [show ((2 : ℝ) ^ (60 : ℝ)) = 2 ^ 60 by norm_num] at this
  have hTG : |(th + fl) * G - Y| ≤ 44 / 2 ^ 69 * Y := by
    rw [← hAG, show (th + fl) * G - A * G = (th + fl - A) * G by ring, abs_mul,
      abs_of_pos hG0, show 44 / 2 ^ 69 * (A * G) = 44 / 2 ^ 69 * A * G by ring]
    exact mul_le_mul_of_nonneg_right hT hG0.le
  have hF : |Y - 1| = Y - 1 := abs_of_pos (by linarith only [hY60])
  rw [hF, show (th + fl) * G - (Y - 1) = ((th + fl) * G - Y) + 1 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  have k : (1 : ℝ) ≤ Y / 2 ^ 60 := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hY60]
  have k2 : 44 / 2 ^ 69 * Y + Y / 2 ^ 60 + 1 / 2 ^ 54 ≤ Y / 2 ^ 54 := by
    have : 44 / 2 ^ 69 * Y + Y / 2 ^ 60 = Y * (44 / 2 ^ 69 + 1 / 2 ^ 60) := by ring
    have k3 : Y * (44 / 2 ^ 69 + 1 / 2 ^ 60) ≤ Y * (1 / 2 ^ 54 - 1 / 2 ^ 113) :=
      mul_le_mul_of_nonneg_left (by norm_num) (by linarith only [hY60])
    have k4 : (1 : ℝ) / 2 ^ 54 ≤ Y / 2 ^ 113 := by
      rw [le_div_iff₀ (by positivity)]; norm_num; linarith only [hY60]
    have e : Y * (1 / 2 ^ 54 - 1 / 2 ^ 113) + Y / 2 ^ 113 = Y / 2 ^ 54 := by ring
    linarith only [this, k3, k4, e]
  have e : (Y - 1) / 2 ^ 54 = Y / 2 ^ 54 - 1 / 2 ^ 54 := by ring
  linarith only [hTG, k, k2, e]

end Mathri.Exp2m1
