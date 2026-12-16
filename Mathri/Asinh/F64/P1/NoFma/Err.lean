/-
The error of the kernel of the FMA-free binary64 `asinh_p1`, `acosh_p1` and `atanh_p1`
(`Mathri.Asinh.lnP1N`) on real numbers, with `u = 2^-53`: `Mathri.Asinh.F64.P1.Err` with the
FMA-free tail of `mathri_log_p1` (`Mathri.Log2.lq64nTail_spec`), `w` within `u·|w*| + 2^-71`
(`Mathri.Log2.lq64n_w`) and the correction `e` rounded twice:

* `p1eN_real`: the correction `RN(RN(d·g) + d)` against `log(1 + A/(1 + w*))`;
* `p1gN_real`: away from `1`, the sum within `0.85u·|y|` before its last rounding;
* `p1nN_real`: near `1`, the tail within `1.86u·|y|`.

The polynomial's error is taken as `φ ≤ 2^-55 + 2^-62`, its bound in `Mathri.Log2.p1Approx`.
-/
module

public import Mathri.Asinh.F64.P1.Err

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `|a·b|` from bounds. -/
private theorem abs_mul_leP {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- `|x|` from a rounding of `X` and `|X| ≤ B`. -/
private theorem rnd_leP {u η x X B : ℝ} (hu : u ≤ 1) (h : |x - X| ≤ u * |X| + η)
    (hX : |X| ≤ B) : |x| ≤ 2 * B + η := by
  have h1 := abs_sub_abs_le_abs_sub x X
  have h2 : u * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right hu (abs_nonneg X)
  linarith only [h1, h2, h, hX]

set_option maxHeartbeats 1000000 in
/-- **The correction without FMA** `e` against `log(1 + A/(1 + w*))`, `A = tlz·r`:
`d = RN(RN(tlz)·r)`, `g = RN(RN(w·w) - w)`, `m = RN(d·g)`, `e = RN(m + d)`, with `w` within
`u·|w*| + 2^-71` of `w*`. -/
theorem p1eN_real {u η tlz r ws w w2 g d1 d m e : ℝ} (hu : u = 1 / 2 ^ 53)
    (hη : η ≤ 1 / 2 ^ 1000) (hr0 : 0 < r) (hr1 : r ≤ 3 / 2) (hws : |ws| ≤ 1 / 54)
    (htlz : |tlz| ≤ 1 / 2 ^ 46) (hA : |tlz * r| ≤ 1 / 2 ^ 47)
    (hw : |w - ws| ≤ u * |ws| + 1 / 2 ^ 71) (hd1 : |d1 - tlz| ≤ u * |tlz| + η)
    (hd : |d - d1 * r| ≤ u * |d1 * r| + η) (hw2 : |w2 - w * w| ≤ u * |w * w| + η)
    (hg : |g - (w2 - w)| ≤ u * |w2 - w| + η) (hm : |m - d * g| ≤ u * |d * g| + η)
    (he : |e - (m + d)| ≤ u * |m + d| + η) :
    |e - Real.log (1 + tlz * r / (1 + ws))| ≤ |tlz * r| * |ws| ^ 3 * (54 / 53) + 1 / 2 ^ 88 ∧
      |e| ≤ 1 / 2 ^ 45 := by
  subst hu
  set A := tlz * r with hAd
  have hw0 := abs_nonneg ws
  have hA0 := abs_nonneg A
  -- `d` against `A`
  have bd1 : |d1| ≤ 2 * (1 / 2 ^ 46) + η := rnd_leP (by norm_num) hd1 htlz
  have bd1r : |d1 * r| ≤ (2 * (1 / 2 ^ 46) + η) * (3 / 2) :=
    abs_mul_leP bd1 (by rw [abs_of_pos hr0]; exact hr1)
  have ed : |d - A| ≤ 1 / 2 ^ 96 := by
    have e1 : d - A = (d - d1 * r) + (d1 - tlz) * r := by rw [hAd]; ring
    have h2 : |(d1 - tlz) * r| ≤ (1 / 2 ^ 53 * (1 / 2 ^ 46) + η) * (3 / 2) := by
      refine abs_mul_leP (hd1.trans ?_) (by rw [abs_of_pos hr0]; exact hr1)
      have := mul_le_mul_of_nonneg_left htlz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [this]
    rw [e1]
    have := abs_add_le (d - d1 * r) ((d1 - tlz) * r)
    have h3 := mul_le_mul_of_nonneg_left bd1r (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    nlinarith only [this, hd, h2, h3, hη]
  have bd : |d| ≤ 1 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub d A; linarith only [this, ed, hA]
  -- `g` against `ws² - ws`
  have bw : |w| ≤ 1 / 53 := by
    have h1 := abs_sub_abs_le_abs_sub w ws
    have h2 := mul_le_mul_of_nonneg_left hws (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [h1, h2, hw, hws]
  have bww : |w * w| ≤ 1 / 53 * (1 / 53) := abs_mul_leP bw bw
  have bw2 : |w2| ≤ 2 * (1 / 53 * (1 / 53)) + η := rnd_leP (by norm_num) hw2 bww
  have bw2w : |w2 - w| ≤ 2 * (1 / 53 * (1 / 53)) + η + 1 / 53 := by
    have := abs_sub w2 w; linarith only [this, bw2, bw]
  have eg : |g - (ws ^ 2 - ws)| ≤ 1 / 2 ^ 50 := by
    have e1 : g - (ws ^ 2 - ws) = (g - (w2 - w)) + (w2 - w * w) + (w - ws) * (w + ws) - (w - ws) := by
      ring
    rw [e1]
    have h1 := abs_sub ((g - (w2 - w)) + (w2 - w * w) + (w - ws) * (w + ws)) (w - ws)
    have h2 := abs_add_three (g - (w2 - w)) (w2 - w * w) ((w - ws) * (w + ws))
    have hws' : |w - ws| ≤ 1 / 2 ^ 53 * (1 / 54) + 1 / 2 ^ 71 := by
      have := mul_le_mul_of_nonneg_left hws (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [this, hw]
    have h3 : |(w - ws) * (w + ws)| ≤ (1 / 2 ^ 53 * (1 / 54) + 1 / 2 ^ 71) * (1 / 53 + 1 / 54) :=
      abs_mul_leP hws' ((abs_add_le w ws).trans (by linarith only [bw, hws]))
    have h4 := mul_le_mul_of_nonneg_left bw2w (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have h5 := mul_le_mul_of_nonneg_left bww (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    nlinarith only [h1, h2, h3, h4, h5, hg, hw2, hws', hη]
  have bg : |g| ≤ 1 / 50 := by
    have := abs_sub_abs_le_abs_sub g (ws ^ 2 - ws)
    have h2 : |ws ^ 2 - ws| ≤ 1 / 54 * (1 / 54) + 1 / 54 := by
      have := abs_sub (ws ^ 2) ws
      rw [abs_pow] at this
      have h3 : |ws| ^ 2 ≤ 1 / 54 * (1 / 54) := by nlinarith only [hws, hw0]
      linarith only [this, h3, hws]
    linarith only [this, eg, h2]
  -- `d·g + d` against `A·(1 - ws + ws²)`
  have edg : |d * g + d - A * (1 + (ws ^ 2 - ws))| ≤ 1 / 2 ^ 94 := by
    have e1 : d * g + d - A * (1 + (ws ^ 2 - ws)) = (d - A) * (1 + g) + A * (g - (ws ^ 2 - ws)) := by
      ring
    rw [e1]
    have h1 := abs_add_le ((d - A) * (1 + g)) (A * (g - (ws ^ 2 - ws)))
    have h2 : |(d - A) * (1 + g)| ≤ 1 / 2 ^ 96 * (1 + 1 / 50) :=
      abs_mul_leP ed ((abs_add_le 1 g).trans (by rw [abs_one]; linarith only [bg]))
    have h3 : |A * (g - (ws ^ 2 - ws))| ≤ 1 / 2 ^ 47 * (1 / 2 ^ 50) := abs_mul_leP hA eg
    linarith only [h1, h2, h3]
  have bdg0 : |d * g| ≤ 1 / 2 ^ 46 * (1 / 50) := abs_mul_leP bd bg
  have bdg : |d * g + d| ≤ 1 / 2 ^ 46 * (1 + 1 / 50) := by
    have e1 : d * g + d = d * (1 + g) := by ring
    rw [e1]
    exact abs_mul_leP bd ((abs_add_le 1 g).trans (by rw [abs_one]; linarith only [bg]))
  have ee : |e - (d * g + d)| ≤ 1 / 2 ^ 97 := by
    have hmd : |m + d| ≤ 1 / 2 ^ 46 * (1 + 1 / 50) + 1 / 2 ^ 90 := by
      have := abs_sub_abs_le_abs_sub (m + d) (d * g + d)
      have h2 := mul_le_mul_of_nonneg_left bdg0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      rw [show m + d - (d * g + d) = m - d * g by ring] at this
      linarith only [this, hm, h2, bdg, hη]
    have e1 : e - (d * g + d) = (e - (m + d)) + (m - d * g) := by ring
    rw [e1]
    have := abs_add_le (e - (m + d)) (m - d * g)
    have h2 := mul_le_mul_of_nonneg_left hmd (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have h3 := mul_le_mul_of_nonneg_left bdg0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, he, hm, h2, h3, hη]
  -- `A·(1 - ws + ws²)` against `A/(1 + ws)`
  have h1w : 0 < 1 + ws := by linarith only [(abs_le.1 hws).1]
  have ecub : |A * (1 + (ws ^ 2 - ws)) - A / (1 + ws)| ≤ |A| * |ws| ^ 3 * (54 / 53) := by
    have e1 : A * (1 + (ws ^ 2 - ws)) - A / (1 + ws) = A * ws ^ 3 / (1 + ws) := by
      field_simp; ring
    rw [e1, abs_div, abs_mul, abs_pow, abs_of_pos h1w, div_le_iff₀ h1w]
    have h2 : 53 / 54 ≤ 1 + ws := by linarith only [(abs_le.1 hws).1]
    have h3 : 0 ≤ |A| * |ws| ^ 3 := by positivity
    nlinarith only [h2, h3]
  -- `log(1 + δ)` against `δ`
  have hδ : |A / (1 + ws)| ≤ 1 / 2 ^ 46 := by
    rw [abs_div, abs_of_pos h1w, div_le_iff₀ h1w]
    have h2 : 53 / 54 ≤ 1 + ws := by linarith only [(abs_le.1 hws).1]
    nlinarith only [hA, h2]
  have elog := p1_log1p_sq (hδ.trans (by norm_num))
  have hδ2 : 2 * (A / (1 + ws)) ^ 2 ≤ 1 / 2 ^ 91 := by
    rw [← sq_abs]
    have := abs_nonneg (A / (1 + ws))
    nlinarith only [hδ, this]
  refine ⟨?_, ?_⟩
  · have e1 : e - Real.log (1 + A / (1 + ws)) = (e - (d * g + d)) +
        (d * g + d - A * (1 + (ws ^ 2 - ws))) + (A * (1 + (ws ^ 2 - ws)) - A / (1 + ws)) -
        (Real.log (1 + A / (1 + ws)) - A / (1 + ws)) := by ring
    rw [e1]
    have h1 := abs_sub ((e - (d * g + d)) + (d * g + d - A * (1 + (ws ^ 2 - ws))) +
      (A * (1 + (ws ^ 2 - ws)) - A / (1 + ws))) (Real.log (1 + A / (1 + ws)) - A / (1 + ws))
    have h2 := abs_add_three (e - (d * g + d)) (d * g + d - A * (1 + (ws ^ 2 - ws)))
      (A * (1 + (ws ^ 2 - ws)) - A / (1 + ws))
    linarith only [h1, h2, ee, edg, ecub, elog, hδ2]
  · have := abs_sub_abs_le_abs_sub e (d * g + d)
    linarith only [this, ee, bdg]

/-- **The general case without FMA**: with `|w|` and `|w*|` at most `0.29·|y|` and the low part
within `Elo ≤ |y|/2^59`, the sum is within `0.85u·|y|` of `y`, the last rounding's `2^-1075`
included. -/
theorem p1gN_real {Y w ws lo Elo εC εT P0 φ : ℝ} (hY : 1 / 128 ≤ |Y|)
    (hw : |w| ≤ 29 / 100 * |Y|) (hws : |ws| ≤ 29 / 100 * |Y|) (hwW : |w| ≤ 1 / 54)
    (hElo : Elo ≤ |Y| / 2 ^ 59) (hlo : |lo| ≤ |Y| / 2 ^ 29) (hC : εC ≤ |Y| / 2 ^ 85)
    (hT : εT ≤ |Y| / 2 ^ 85) (hφ : φ ≤ 1 / 2 ^ 55 + 1 / 2 ^ 62)
    (hP : |w * P0 - Real.log (1 + w) / 1| ≤ φ * |w|)
    (hlw : |Real.log (1 + w)| ≤ |w| / (1 - 1 / 54)) :
    εC + εT + Elo + (1 / 2 ^ 53 * |w * P0 + lo| + 16 / 2 ^ 53 * (w * w) + 4 / 2 ^ 53 * |lo| +
      |w| / 2 ^ 71 + 1 / 2 ^ 185) + φ * |w| + (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / (1 - 1 / 54) / 1 +
      1 / 2 ^ 1075 ≤ 85 / 100 * (1 / 2 ^ 53) * |Y| := by
  rw [div_one] at hP ⊢
  have hY0 := abs_nonneg Y
  have hw0 := abs_nonneg w
  have hlogL : |Real.log (1 + w)| ≤ 54 / 53 * |w| := by
    have e : |w| / (1 - 1 / 54) = 54 / 53 * |w| := by field_simp; ring
    linarith only [hlw, e]
  have hwP : |w * P0 + lo| ≤ 54 / 53 * |w| + φ * |w| + |lo| := by
    have := abs_add_le (w * P0) lo
    have h2 := abs_sub_abs_le_abs_sub (w * P0) (Real.log (1 + w))
    linarith only [this, h2, hP, hlogL]
  have hφw : φ * |w| ≤ (1 / 2 ^ 55 + 1 / 2 ^ 62) * (29 / 100 * |Y|) :=
    mul_le_mul hφ hw hw0 (by norm_num)
  have hww : w * w ≤ 1 / 54 * (29 / 100 * |Y|) := by
    have h1 : w * w = |w| * |w| := (abs_mul_abs_self w).symm
    rw [h1]; exact mul_le_mul hwW hw hw0 (by norm_num)
  have hwsL : (1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) / (1 - 1 / 54) =
      54 / 53 * (1 / 2 ^ 53 * |ws|) + 54 / 53 * (1 / 2 ^ 71) := by field_simp; ring
  have hηY : (1 : ℝ) / 2 ^ 71 ≤ |Y| / 2 ^ 64 := by
    have : (1 : ℝ) / 2 ^ 71 = 1 / 128 / 2 ^ 64 := by norm_num
    linarith only [this, hY]
  have hη2 : (1 : ℝ) / 2 ^ 185 + 1 / 2 ^ 1075 ≤ |Y| / 2 ^ 170 := by
    have : (1 : ℝ) / 2 ^ 185 + 1 / 2 ^ 1075 ≤ 1 / 128 / 2 ^ 170 := by norm_num
    linarith only [this, hY]
  rw [hwsL]
  have hlo0 := abs_nonneg lo
  linarith only [hwP, hφw, hww, hws, hw, hElo, hlo, hC, hT, hηY, hη2, hY0, hw0,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53),
    mul_le_mul_of_nonneg_left hww (by norm_num : (0 : ℝ) ≤ 16 / 2 ^ 53)]

/-- **Near `1` with `k = 0`, without FMA**: the result is the tail `t` on `(w, lo2)`, `lo2` within
`|w|/2^58 + 2^-87` of `D`: within `1.86u·|y|` of `y = log(1 + w) + D`. -/
theorem p1nN_real {w t P0 φ lo2 D Y : ℝ}
    (hwW : |w| ≤ 1 / 54) (hφ : φ ≤ 1 / 2 ^ 55 + 1 / 2 ^ 62)
    (hP : |w * P0 - Real.log (1 + w) / 1| ≤ φ * |w|)
    (hlw : 54 / 55 * |w| ≤ |Real.log (1 + w)|) (hY : Y = Real.log (1 + w) + D)
    (hY28 : 1 / 2 ^ 28 ≤ |Y|) (hD : |D| ≤ 1 / 2 ^ 44) (hlo2' : |lo2 - D| ≤ |w| / 2 ^ 58 + 1 / 2 ^ 87)
    (hlo2b : |lo2| ≤ 1 / 2 ^ 44)
    (ht : |t - (w * P0 + lo2)| ≤ 1 / 2 ^ 53 * |w * P0 + lo2| + 16 / 2 ^ 53 * (w * w) +
      4 / 2 ^ 53 * |lo2| + |w| / 2 ^ 71 + 1 / 2 ^ 185) :
    |t - Y| ≤ 186 / 100 * (1 / 2 ^ 53) * |Y| := by
  rw [div_one] at hP
  have hw0 := abs_nonneg w
  have hY0 := abs_nonneg Y
  have hDY : |D| ≤ |Y| / 2 ^ 16 := by
    have : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 28 / 2 ^ 16 := by norm_num
    linarith only [hD, this, hY28]
  have hlY : |Real.log (1 + w)| ≤ |Y| + |D| := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + w)) (-D)
    rw [abs_neg, sub_neg_eq_add, ← hY] at this; linarith only [this]
  have hwY : |w| ≤ 103 / 100 * |Y| := by linarith only [hlw, hlY, hDY, hY0]
  have hlo2 : |lo2 - D| ≤ |Y| / 2 ^ 57 := by
    have : (1 : ℝ) / 2 ^ 87 ≤ 1 / 2 ^ 28 / 2 ^ 59 := by norm_num
    linarith only [hlo2', hwY, this, hY28, hY0]
  have hwP : |w * P0 + lo2| ≤ |Y| + φ * |w| + |Y| / 2 ^ 57 := by
    have e1 : w * P0 + lo2 = Y + (w * P0 - Real.log (1 + w)) + (lo2 - D) := by rw [hY]; ring
    rw [e1]
    have := abs_add_three Y (w * P0 - Real.log (1 + w)) (lo2 - D)
    linarith only [this, hP, hlo2]
  have hφw : φ * |w| ≤ (1 / 2 ^ 55 + 1 / 2 ^ 62) * (103 / 100 * |Y|) :=
    mul_le_mul hφ hwY hw0 (by norm_num)
  have hww : w * w ≤ 1 / 54 * (103 / 100 * |Y|) := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul hwW hwY hw0 (by norm_num)
  have hηY : (1 : ℝ) / 2 ^ 185 ≤ |Y| / 2 ^ 150 := by
    have : (1 : ℝ) / 2 ^ 185 ≤ 1 / 2 ^ 28 / 2 ^ 150 := by norm_num
    linarith only [this, hY28]
  have hlo2Y : |lo2| ≤ |Y| / 2 ^ 16 := by
    have : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 28 / 2 ^ 16 := by norm_num
    linarith only [hlo2b, this, hY28]
  have e1 : t - Y = (t - (w * P0 + lo2)) + (w * P0 - Real.log (1 + w)) + (lo2 - D) := by
    rw [hY]; ring
  rw [e1]
  have h1 := abs_add_three (t - (w * P0 + lo2)) (w * P0 - Real.log (1 + w)) (lo2 - D)
  linarith only [h1, ht, hP, hlo2, hφw, hww, hηY, hlo2Y, hY0, hwY,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53),
    mul_le_mul_of_nonneg_left hww (by norm_num : (0 : ℝ) ≤ 16 / 2 ^ 53),
    mul_le_mul_of_nonneg_left hlo2Y (by norm_num : (0 : ℝ) ≤ 4 / 2 ^ 53)]

end Mathri.Asinh
