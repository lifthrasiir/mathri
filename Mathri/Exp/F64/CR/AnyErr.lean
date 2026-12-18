/-
The error of `exp_cr`'s fast path in the caller's mode (`Mathri.Exp.acKer`), on real numbers: each
operation rounds in a mode `m`, within `2u·|z| + 2η` of its exact result (`Mathri.F64.weakM`'s form:
`2^-52·|z| + 2^-199`).

* `acTl_real`: the table product `th + tl` within `2^-98` of `(a + al)·(b + bl)`, `|tl| ≤ (2 + th)/2^52 + 2^-98`.
* `acQ_real`: `q = z·fma(z, fma(z, C4, C3), 1/2)` within `2^-62` of `z/2 + c3·z² + c4·z³`.
* `acApprox`: `z·(1 + z/2 + c3·z² + c4·z³)` within `2^-63 + 2^-68` of `e^zt - 1` for `z` within
  `2^-63` of `zt`.
* `acMain_real`: `th + fl` within `13·th/2^65` of `T·e^zt`, and `|fl| ≤ th/2^12`.
-/
module

public import Mathri.F64.Err
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Mathri.Exp

open Mathri.F64

set_option maxHeartbeats 1000000 in
/-- **The table product** in any mode: `th` rounds `a·b`, `e1` rounds `a·b - th`, `m1`, `m2` round
`a·bl` and `al·b`, `mm` their sum, `tl` the sum `e1 + mm`. -/
theorem acTl_real {a al b bl th e1 m1 m2 mm tl : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 19785 / 10000) (hb1 : 1 ≤ b) (hb2 : b ≤ 101072 / 100000)
    (hal : |al| ≤ a / 2 ^ 53) (hbl : |bl| ≤ b / 2 ^ 53)
    (eth : |th - a * b| ≤ 1 / 2 ^ 51)
    (ee1 : |e1 - (a * b + -th)| ≤ 1 / 4503599627370496 * |a * b + -th| + 1 / 2 ^ 199)
    (em1 : |m1 - a * bl| ≤ 1 / 4503599627370496 * |a * bl| + 1 / 2 ^ 199)
    (em2 : |m2 - al * b| ≤ 1 / 4503599627370496 * |al * b| + 1 / 2 ^ 199)
    (emm : |mm - (m1 + m2)| ≤ 1 / 4503599627370496 * |m1 + m2| + 1 / 2 ^ 199)
    (etl : |tl - (e1 + mm)| ≤ 1 / 4503599627370496 * |e1 + mm| + 1 / 2 ^ 199) :
    |tl| ≤ (2 + th) / 2 ^ 52 + 1 / 2 ^ 98 ∧ |th + tl - (a + al) * (b + bl)| ≤ 1 / 2 ^ 98 := by
  have hab : a * b ≤ 19785 / 10000 * (101072 / 100000) :=
    mul_le_mul ha2 hb2 (by linarith only [hb1]) (by norm_num)
  have hab1 : 1 ≤ a * b := by nlinarith only [ha1, hb1]
  have hd : |a * b + -th| ≤ 1 / 2 ^ 51 := by
    rw [show a * b + -th = -(th - a * b) by ring, abs_neg]; exact eth
  have he1a : |e1| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 102 := by
    have := abs_le_of_sub ee1
    have h2 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hd, h2]
  have habl : |a * bl| ≤ a * b / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < a by linarith only [ha1])]
    calc a * |bl| ≤ a * (b / 2 ^ 53) := mul_le_mul_of_nonneg_left hbl (by linarith only [ha1])
      _ = a * b / 2 ^ 53 := by ring
  have halb : |al * b| ≤ a * b / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < b by linarith only [hb1])]
    calc |al| * b ≤ a / 2 ^ 53 * b := mul_le_mul_of_nonneg_right hal (by linarith only [hb1])
      _ = a * b / 2 ^ 53 := by ring
  have hm1a : |m1| ≤ a * b / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub em1
    have h2 := mul_le_mul_of_nonneg_left habl (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, habl, h2]
  have hm2a : |m2| ≤ a * b / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub em2
    have h2 := mul_le_mul_of_nonneg_left halb (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, halb, h2]
  have hm12 : |m1 + m2| ≤ 2 * (a * b / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199) :=
    (abs_add_le _ _).trans (by linarith only [hm1a, hm2a])
  have hm12' : |m1 + m2| ≤ 1 / 2 ^ 50 := hm12.trans (by nlinarith only [hab])
  have hmma : |mm| ≤ 2 * (a * b / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199) + 1 / 2 ^ 101 := by
    have := abs_le_of_sub emm
    have h2 := mul_le_mul_of_nonneg_left hm12' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hm12, h2]
  have hs : |e1 + mm| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 102 +
      (2 * (a * b / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199) + 1 / 2 ^ 101) :=
    (abs_add_le _ _).trans (by linarith only [he1a, hmma])
  have hs' : |e1 + mm| ≤ 1 / 2 ^ 49 := hs.trans (by nlinarith only [hab])
  have halbl : |al * bl| ≤ a / 2 ^ 53 * (b / 2 ^ 53) := pm hal hbl
  have halbl' : a / 2 ^ 53 * (b / 2 ^ 53) ≤ 1 / 2 ^ 104 := by
    have : a / 2 ^ 53 * (b / 2 ^ 53) = a * b / 2 ^ 106 := by ring
    rw [this]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hab]
  have htl2 := mul_le_mul_of_nonneg_left hs' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  constructor
  · have := abs_le_of_sub etl
    have hth : a * b ≤ th + 1 / 2 ^ 51 := by
      have := (abs_le.1 eth).1; linarith only [this]
    have hab2 : a * b / 2 ^ 53 ≤ (th + 1 / 2 ^ 51) / 2 ^ 53 := by
      apply div_le_div_of_nonneg_right hth (by norm_num)
    linarith only [this, hs, htl2, hab2]
  · have e : th + tl - (a + al) * (b + bl) = (tl - (e1 + mm)) + (e1 - (a * b + -th)) +
        (mm - (m1 + m2)) + (m1 - a * bl) + (m2 - al * b) - al * bl := by ring
    rw [e]
    have := abs_add4 ((tl - (e1 + mm)) + (e1 - (a * b + -th))) (mm - (m1 + m2)) (m1 - a * bl)
      (m2 - al * b)
    have h2 := abs_add_le (tl - (e1 + mm)) (e1 - (a * b + -th))
    have h3 := abs_sub ((tl - (e1 + mm)) + (e1 - (a * b + -th)) + (mm - (m1 + m2)) +
      (m1 - a * bl) + (m2 - al * b)) (al * bl)
    have b1 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have b2 := mul_le_mul_of_nonneg_left hm12' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have b3 := mul_le_mul_of_nonneg_left (habl.trans (show a * b / 2 ^ 53 ≤ 1 / 2 ^ 52 by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hab]))
      (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have b4 := mul_le_mul_of_nonneg_left (halb.trans (show a * b / 2 ^ 53 ≤ 1 / 2 ^ 52 by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hab]))
      (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, h2, h3, etl, ee1, emm, em1, em2, htl2, b1, b2, b3, b4, halbl, halbl']

set_option maxHeartbeats 1000000 in
/-- **The polynomial** `q = z·fma(z, fma(z, C4, C3), 1/2)` in any mode: `a1`, `a2`, `q` its three
roundings. -/
theorem acQ_real {z c3 c4 a1 a2 q : ℝ} (hz : |z| ≤ 1 / 5899) (hc3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50)
    (hc4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50)
    (ea1 : |a1 - (z * c4 + c3)| ≤ 1 / 4503599627370496 * |z * c4 + c3| + 1 / 2 ^ 199)
    (ea2 : |a2 - (z * a1 + 1 / 2)| ≤ 1 / 4503599627370496 * |z * a1 + 1 / 2| + 1 / 2 ^ 199)
    (eq : |q - z * a2| ≤ 1 / 4503599627370496 * |z * a2| + 1 / 2 ^ 199) :
    |q - (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 1 / 2 ^ 62 ∧
      |1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ 1 / 11000 := by
  have hc3a : |c3| ≤ 17 / 100 := by
    have := abs_le_of_sub hc3; norm_num at this ⊢; linarith only [this]
  have hc4a : |c4| ≤ 1 / 20 := by
    have := abs_le_of_sub hc4; norm_num at this ⊢; linarith only [this]
  have hzc4 : |z * c4| ≤ 1 / 5899 * (1 / 20) := pm hz hc4a
  have hs1 : |z * c4 + c3| ≤ 1 / 5 := (abs_add_le _ _).trans (by linarith only [hzc4, hc3a])
  have ha1 : |a1| ≤ 1 / 4 := by
    have := abs_le_of_sub ea1
    have h2 := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hs1, h2]
  have hza1 : |z * a1| ≤ 1 / 5899 * (1 / 4) := pm hz ha1
  have hs2 : |z * a1 + 1 / 2| ≤ 51 / 100 := (abs_add_le _ _).trans (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hza1])
  have ha2 : |a2| ≤ 52 / 100 := by
    have := abs_le_of_sub ea2
    have h2 := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hs2, h2]
  have hza2 : |z * a2| ≤ 1 / 5899 * (52 / 100) := pm hz ha2
  -- the errors
  have d1 : |a1 - (z * c4 + c3)| ≤ 1 / 2 ^ 54 := by
    have h2 := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ea1, h2]
  have d2 : |a2 - (z * (z * c4 + c3) + 1 / 2)| ≤ 1 / 2 ^ 52 := by
    have h2 := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have h3 : |z * (a1 - (z * c4 + c3))| ≤ 1 / 5899 * (1 / 2 ^ 54) := pm hz d1
    have e : a2 - (z * (z * c4 + c3) + 1 / 2) = (a2 - (z * a1 + 1 / 2)) +
        z * (a1 - (z * c4 + c3)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ea2, h2, h3]
  have d3 : |z * (a2 - (z * (z * c4 + c3) + 1 / 2))| ≤ 1 / 5899 * (1 / 2 ^ 52) := pm hz d2
  have h4 := mul_le_mul_of_nonneg_left hza2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  constructor
  · have e : q - (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3) = (q - z * a2) +
        z * (a2 - (z * (z * c4 + c3) + 1 / 2)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [eq, h4, d3]
  · have e : 1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3 = z * (1 / 2 + z * (c3 + z * c4)) := by ring
    rw [e]
    have hzc : |z * c4| ≤ 1 / 5899 * (1 / 20) := hzc4
    have hi : |c3 + z * c4| ≤ 17 / 100 + 1 / 5899 * (1 / 20) :=
      (abs_add_le _ _).trans (by linarith only [hc3a, hzc])
    have hi2 : |z * (c3 + z * c4)| ≤ 1 / 5899 * (17 / 100 + 1 / 5899 * (1 / 20)) := pm hz hi
    have hi3 : |1 / 2 + z * (c3 + z * c4)| ≤ 1 / 2 + 1 / 5899 * (17 / 100 + 1 / 5899 * (1 / 20)) :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hi2])
    exact (pm hz hi3).trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The approximation**: `z·(1 + z/2 + c3·z² + c4·z³)` against `e^zt - 1`, for `z` within
`2^-63` of `zt`. -/
theorem acApprox {z zt c3 c4 : ℝ} (hz : |z| ≤ 1 / 5899) (hzz : |z - zt| ≤ 1 / 2 ^ 63)
    (hc3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50) (hc4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50) :
    |z * (1 + (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)) - (Real.exp zt - 1)| ≤
      1 / 2 ^ 63 + 1 / 2 ^ 68 := by
  have hb := Real.exp_bound (x := z) (by linarith only [hz]) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have h5 : |z| ^ 5 ≤ (1 / 5899) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hz 5
  have hz3 : |z ^ 3| ≤ (1 / 5899) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hz4 : |z ^ 4| ≤ (1 / 5899) ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have b3 := pm hz3 hc3
  have b4 := pm hz4 hc4
  have hb' : |Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)| ≤ |z| ^ 5 / 100 := by
    convert hb using 2; ring
  have hA : |z * (1 + (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)) - (Real.exp z - 1)| ≤ 1 / 2 ^ 69 := by
    have e : z * (1 + (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)) - (Real.exp z - 1) =
        -(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) + z ^ 3 * (c3 - 1 / 6) +
          z ^ 4 * (c4 - 1 / 24) := by ring
    rw [e]
    have t1 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)) +
      z ^ 3 * (c3 - 1 / 6)) (z ^ 4 * (c4 - 1 / 24))
    have t2 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)))
      (z ^ 3 * (c3 - 1 / 6))
    rw [abs_neg] at t2
    linarith only [t1, t2, hb', h5, b3, b4]
  -- from `z` to `zt`
  set d := z - zt with hdd
  have hd1 : |d| ≤ 1 := by linarith only [hzz]
  have h1 := Real.abs_exp_sub_one_sub_id_le hd1
  have hd2 : d ^ 2 ≤ |d| * (1 / 2 ^ 63) := by
    rw [sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_left hzz (abs_nonneg _)
  have hed : |Real.exp d - 1| ≤ |d| * (1 + 1 / 2 ^ 63) := by
    have : |Real.exp d - 1| ≤ |d| + d ^ 2 := by
      have e : Real.exp d - 1 = (Real.exp d - 1 - d) + d := by ring
      rw [e]; exact (abs_add_le _ _).trans (by linarith only [h1])
    linarith only [this, hd2]
  have hzt : |zt| ≤ 1 / 5898 := by
    have := abs_le_of_sub (show |zt - z| ≤ 1 / 2 ^ 63 by rw [abs_sub_comm]; exact hzz)
    linarith only [this, hz]
  have hezt : |Real.exp zt| ≤ 1 + 1 / 2000 := by
    have h := Real.abs_exp_sub_one_le (show |zt| ≤ 1 by linarith only [hzt])
    have := abs_le_of_sub h
    rw [abs_one] at this; linarith only [this, h, hzt]
  have e2 : Real.exp z - Real.exp zt = Real.exp zt * (Real.exp d - 1) := by
    rw [hdd, mul_sub, ← Real.exp_add]; ring_nf
  have hdiff : |Real.exp z - Real.exp zt| ≤ (1 + 1 / 2000) * ((1 / 2 ^ 63) * (1 + 1 / 2 ^ 63)) := by
    rw [e2]
    exact pm hezt (hed.trans (mul_le_mul_of_nonneg_right hzz (by norm_num)))
  have e : z * (1 + (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)) - (Real.exp zt - 1) =
      (z * (1 + (1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)) - (Real.exp z - 1)) +
      (Real.exp z - Real.exp zt) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hA, hdiff]

set_option maxHeartbeats 1000000 in
/-- **The kernel's error in any mode**, on real numbers: `T` the exact table value, `Ez = e^zt - 1`,
`qe` the exact polynomial, `tz`, `w`, `fl` the roundings of `th·z`, `tz·q + tz` and `w + tl`. -/
theorem acMain_real {th tl T z q qe Ez tz w fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ (2 + th) / 2 ^ 52 + 1 / 2 ^ 98)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 96)
    (hz : |z| ≤ 1 / 5899)
    (hq : |q - qe| ≤ 1 / 2 ^ 62)
    (hqa : |qe| ≤ 1 / 11000)
    (hE : |z * (1 + qe) - Ez| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 68)
    (etz : |tz - th * z| ≤ 1 / 4503599627370496 * |th * z| + 1 / 2 ^ 199)
    (ew : |w - (tz * q + tz)| ≤ 1 / 4503599627370496 * |tz * q + tz| + 1 / 2 ^ 199)
    (efl : |fl - (w + tl)| ≤ 1 / 4503599627370496 * |w + tl| + 1 / 2 ^ 199) :
    |th + fl - T * (1 + Ez)| ≤ 13 * th / 2 ^ 65 ∧ |fl| ≤ th / 2 ^ 12 := by
  have hth0 : 0 < th := by linarith only [h1]
  have hzth : |th * z| ≤ th * (1 / 5899) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hz hth0.le
  have hqb : |q| ≤ 1 / 11000 + 1 / 2 ^ 62 := by have := abs_le_of_sub hq; linarith only [this, hqa]
  have hP : |1 + q| ≤ 1 + 1 / 10000 := (abs_add_le _ _).trans (by norm_num; linarith only [hqb])
  have hPe : |1 + qe| ≤ 1 + 1 / 10000 := (abs_add_le _ _).trans (by norm_num; linarith only [hqa])
  -- tz
  have etz' : |tz - th * z| ≤ th * (1 / 5899) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzth (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [etz, this]
  have htz : |tz| ≤ th * (1 / 5899) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub etz'; linarith only [this, hzth]
  have htz2 : |tz| ≤ th * (1 / 5898) := by
    have : (1 : ℝ) / 2 ^ 199 ≤ th * (1 / 2 ^ 199) := by nlinarith only [h1]
    linarith only [htz, this, h1]
  -- w
  have htzP : |tz * q + tz| ≤ th * (1 / 5898) * (1 + 1 / 10000) := by
    rw [show tz * q + tz = tz * (1 + q) by ring]; exact pm htz2 hP
  have ew' : |w - (tz * q + tz)| ≤ th * (1 / 5898) * (1 + 1 / 10000) / 4503599627370496 +
      1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left htzP (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ew, this]
  have hw : |w| ≤ th * (1 / 5897) := by
    have a1 := abs_le_of_sub ew'
    have a2 : (1 : ℝ) / 2 ^ 199 ≤ th * (1 / 2 ^ 199) := by nlinarith only [h1]
    linarith only [a1, a2, htzP, h1]
  -- fl
  have htl2 : |tl| ≤ th / 2 ^ 50 := by
    have : (2 + th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ th / 2 ^ 50 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [h1]
    linarith only [htl, this]
  have hwtl : |w + tl| ≤ th * (1 / 5897) + th / 2 ^ 50 := (abs_add_le _ _).trans (by
    linarith only [hw, htl2])
  have efl' : |fl - (w + tl)| ≤ (th * (1 / 5897) + th / 2 ^ 50) / 4503599627370496 +
      1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hwtl (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [efl, this]
  -- the sum
  set P := 1 + q with hPd
  set Pe := 1 + qe with hPed
  have X1 : |(tz - th * z) * P| ≤ (th * (1 / 5899) / 4503599627370496 + 1 / 2 ^ 199) *
      (1 + 1 / 10000) := pm etz' hP
  have X2 : |th * z * (q - qe)| ≤ th * (1 / 5899) * (1 / 2 ^ 62) := pm hzth hq
  have X3 : |th * (z * Pe - Ez)| ≤ th * (1 / 2 ^ 63 + 1 / 2 ^ 68) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hE hth0.le
  have hEz : |Ez| ≤ 1 / 5898 := by
    have := abs_le_of_sub (show |Ez - z * Pe| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 68 by
      rw [abs_sub_comm]; exact hE)
    have h3 : |z * Pe| ≤ 1 / 5899 * (1 + 1 / 10000) := pm hz hPe
    linarith only [this, h3]
  have hEz1 : |1 + Ez| ≤ 1 + 1 / 5000 := (abs_add_le _ _).trans (by norm_num; linarith only [hEz])
  have X4 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 96 * (1 + 1 / 5000) := pm hH hEz1
  have X5 : |tl * Ez| ≤ ((2 + th) / 2 ^ 52 + 1 / 2 ^ 98) * (1 / 5898) := pm htl hEz
  have e : th + fl - T * (1 + Ez) = (fl - (w + tl)) + (w - (tz * q + tz)) + (tz - th * z) * P +
      th * z * (q - qe) + th * (z * Pe - Ez) + (th + tl - T) * (1 + Ez) - tl * Ez := by
    rw [hPd, hPed]; ring
  have hsum : |th + fl - T * (1 + Ez)| ≤ |fl - (w + tl)| + |w - (tz * q + tz)| +
      |(tz - th * z) * P| + |th * z * (q - qe)| + |th * (z * Pe - Ez)| +
      |(th + tl - T) * (1 + Ez)| + |tl * Ez| := by
    rw [e]
    have a1 := abs_sub ((fl - (w + tl)) + (w - (tz * q + tz)) + (tz - th * z) * P +
      th * z * (q - qe) + th * (z * Pe - Ez) + (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add_le ((fl - (w + tl)) + (w - (tz * q + tz)) + (tz - th * z) * P +
      th * z * (q - qe) + th * (z * Pe - Ez)) ((th + tl - T) * (1 + Ez))
    have a3 := abs_add_le ((fl - (w + tl)) + (w - (tz * q + tz)) + (tz - th * z) * P +
      th * z * (q - qe)) (th * (z * Pe - Ez))
    have a4 := abs_add4 (fl - (w + tl)) (w - (tz * q + tz)) ((tz - th * z) * P)
      (th * z * (q - qe))
    linarith only [a1, a2, a3, a4]
  have hsmall : (1 : ℝ) / 2 ^ 96 ≤ th * (1 / 2 ^ 96) := by nlinarith only [h1]
  constructor
  · linarith only [hsum, efl', ew', X1, X2, X3, X4, X5, hsmall, h1]
  · have := abs_le_of_sub efl'
    linarith only [this, hwtl, h1]

end Mathri.Exp
