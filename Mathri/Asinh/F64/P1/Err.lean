/-
The error of the kernel of the binary64 `asinh_p1`, `acosh_p1` and `atanh_p1`
(`Mathri.Asinh.F64.P1.Kernel`) on real numbers, with `u = 2^-53`.

* `p1e_real`: the correction `e = RN(d·RN(RN(w·w) - w) + d)`, `d ≈ A = tlz·R`, against
  `log(1 + A/(1 + w*))`: within `|A|·|w*|³·54/53 + 2^-92`.
* `p1g_real`: off the intervals near `1`, or with `k ≠ 0`, the sum `s + t` is within `0.85u·|y|`
  (`Mathri.Log2.lq64_gen_real`, with the error of the low part `Elo` in place of one rounding);
* `p1n_real`: near `1` with `k = 0`, the result `t` is within `1.86u·|y|`;
* `p1_last`: the last rounding of a sum within `0.85u·|y|` is within `1.86u·|y|`.
-/
module

public import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `log(1 + ε)` to first order. -/
theorem p1_log1p_sq {ε : ℝ} (h : |ε| ≤ 1 / 2) : |Real.log (1 + ε) - ε| ≤ 2 * ε ^ 2 := by
  have k := Real.abs_log_sub_add_sum_range_le (x := -ε) (by rw [abs_neg]; linarith only [h]) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at k
  norm_num at k
  have hε := abs_nonneg ε
  have h2 : ε ^ 2 / (1 - |ε|) ≤ 2 * ε ^ 2 := by
    rw [div_le_iff₀ (by linarith only [h])]
    have := sq_nonneg ε
    nlinarith only [this, h, hε]
  rw [show Real.log (1 + ε) - ε = -ε + Real.log (1 + ε) by ring]
  linarith only [k, h2]

/-- `|a·b|` from bounds. -/
private theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- `|x|` from a rounding of `X` and `|X| ≤ B`. -/
private theorem rnd_le {u η x X B : ℝ} (hu : u ≤ 1) (h : |x - X| ≤ u * |X| + η)
    (hX : |X| ≤ B) : |x| ≤ 2 * B + η := by
  have h1 := abs_sub_abs_le_abs_sub x X
  have h2 : u * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right hu (abs_nonneg X)
  linarith only [h1, h2, h, hX]

set_option maxHeartbeats 1000000 in
/-- **The correction** `e` against `log(1 + A/(1 + w*))`, `A = tlz·r`: `d = RN(RN(tlz)·r)`,
`g = RN(RN(w·w) - w)`, `e = RN(d·g + d) ≈ A·(1 - w* + w*²)`. -/
theorem p1e_real {u η tlz r ws w w2 g d1 d e : ℝ} (hu : u = 1 / 2 ^ 53)
    (hη : η ≤ 1 / 2 ^ 1000) (hr0 : 0 < r) (hr1 : r ≤ 3 / 2) (hws : |ws| ≤ 1 / 54)
    (htlz : |tlz| ≤ 1 / 2 ^ 46) (hA : |tlz * r| ≤ 1 / 2 ^ 47)
    (hw : |w - ws| ≤ u * |ws| + η) (hd1 : |d1 - tlz| ≤ u * |tlz| + η)
    (hd : |d - d1 * r| ≤ u * |d1 * r| + η) (hw2 : |w2 - w * w| ≤ u * |w * w| + η)
    (hg : |g - (w2 - w)| ≤ u * |w2 - w| + η) (he : |e - (d * g + d)| ≤ u * |d * g + d| + η) :
    |e - Real.log (1 + tlz * r / (1 + ws))| ≤ |tlz * r| * |ws| ^ 3 * (54 / 53) + 1 / 2 ^ 88 ∧
      |e| ≤ 1 / 2 ^ 45 := by
  subst hu
  set A := tlz * r with hAd
  have hw0 := abs_nonneg ws
  have hA0 := abs_nonneg A
  -- `d` against `A`
  have bd1 : |d1| ≤ 2 * (1 / 2 ^ 46) + η := rnd_le (by norm_num) hd1 htlz
  have bd1r : |d1 * r| ≤ (2 * (1 / 2 ^ 46) + η) * (3 / 2) :=
    abs_mul_le bd1 (by rw [abs_of_pos hr0]; exact hr1)
  have ed : |d - A| ≤ 1 / 2 ^ 96 := by
    have e1 : d - A = (d - d1 * r) + (d1 - tlz) * r := by rw [hAd]; ring
    have h2 : |(d1 - tlz) * r| ≤ (1 / 2 ^ 53 * (1 / 2 ^ 46) + η) * (3 / 2) := by
      refine abs_mul_le (hd1.trans ?_) (by rw [abs_of_pos hr0]; exact hr1)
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
    linarith only [h1, h2, hw, hws, hη]
  have bww : |w * w| ≤ 1 / 53 * (1 / 53) := abs_mul_le bw bw
  have bw2 : |w2| ≤ 2 * (1 / 53 * (1 / 53)) + η := rnd_le (by norm_num) hw2 bww
  have bw2w : |w2 - w| ≤ 2 * (1 / 53 * (1 / 53)) + η + 1 / 53 := by
    have := abs_sub w2 w; linarith only [this, bw2, bw]
  have eg : |g - (ws ^ 2 - ws)| ≤ 1 / 2 ^ 50 := by
    have e1 : g - (ws ^ 2 - ws) = (g - (w2 - w)) + (w2 - w * w) + (w - ws) * (w + ws) - (w - ws) := by
      ring
    rw [e1]
    have h1 := abs_sub ((g - (w2 - w)) + (w2 - w * w) + (w - ws) * (w + ws)) (w - ws)
    have h2 := abs_add_three (g - (w2 - w)) (w2 - w * w) ((w - ws) * (w + ws))
    have hws' : |w - ws| ≤ 1 / 2 ^ 53 * (1 / 54) + η := by
      have := mul_le_mul_of_nonneg_left hws (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [this, hw]
    have h3 : |(w - ws) * (w + ws)| ≤ (1 / 2 ^ 53 * (1 / 54) + η) * (1 / 53 + 1 / 54) :=
      abs_mul_le hws' ((abs_add_le w ws).trans (by linarith only [bw, hws]))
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
      abs_mul_le ed ((abs_add_le 1 g).trans (by rw [abs_one]; linarith only [bg]))
    have h3 : |A * (g - (ws ^ 2 - ws))| ≤ 1 / 2 ^ 47 * (1 / 2 ^ 50) := abs_mul_le hA eg
    linarith only [h1, h2, h3]
  have bdg : |d * g + d| ≤ 1 / 2 ^ 46 * (1 + 1 / 50) := by
    have e1 : d * g + d = d * (1 + g) := by ring
    rw [e1]
    exact abs_mul_le bd ((abs_add_le 1 g).trans (by rw [abs_one]; linarith only [bg]))
  have ee : |e - (d * g + d)| ≤ 1 / 2 ^ 97 := by
    have := mul_le_mul_of_nonneg_left bdg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [he, this, hη]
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

/-- **The general case**: with `|w|` and `|w*|` at most `0.29·|y|` and the low part within
`Elo ≤ |y|/2^57`, the sum is within `0.85u·|y|` of `y`, the last rounding's `η` included. -/
theorem p1g_real {u η Y w ws lo Elo εC εT P0 φ : ℝ} (hu : u = 1 / 2 ^ 53) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2 ^ 1000) (hY : 1 / 128 ≤ |Y|)
    (hw : |w| ≤ 29 / 100 * |Y|) (hws : |ws| ≤ 29 / 100 * |Y|) (hwW : |w| ≤ 1 / 54)
    (hElo : Elo ≤ |Y| / 2 ^ 57) (hlo : |lo| ≤ |Y| / 2 ^ 29) (hC : εC ≤ |Y| / 2 ^ 85)
    (hT : εT ≤ |Y| / 2 ^ 85) (hφ : φ ≤ 1 / 2 ^ 54)
    (hP : |w * P0 - Real.log (1 + w) / 1| ≤ φ * |w|)
    (hlw : |Real.log (1 + w)| ≤ |w| / (1 - 1 / 54)) :
    εC + εT + Elo + (u * |w * P0 + lo| + (3 * u + 11 / 10 * (3 / 2 ^ 53)) * (w * w) +
      11 / 10 * u * |lo| + 4 * η) + φ * |w| + (u * |ws| + η) / (1 - 1 / 54) / 1 + η ≤
        85 / 100 * u * |Y| := by
  subst hu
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
  have hφw : φ * |w| ≤ 1 / 2 ^ 54 * (29 / 100 * |Y|) := mul_le_mul hφ hw hw0 (by norm_num)
  have hww : w * w ≤ 1 / 54 * (29 / 100 * |Y|) := by
    have h1 : w * w = |w| * |w| := (abs_mul_abs_self w).symm
    rw [h1]; exact mul_le_mul hwW hw hw0 (by norm_num)
  have hwsL : (1 / 2 ^ 53 * |ws| + η) / (1 - 1 / 54) =
      54 / 53 * (1 / 2 ^ 53 * |ws|) + 54 / 53 * η := by field_simp; ring
  have hηY : η ≤ |Y| / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 128 / 2 ^ 900 := by norm_num
    linarith only [hη, this, hY]
  rw [hwsL]
  have hlo0 := abs_nonneg lo
  linarith only [hwP, hφw, hww, hws, hw, hElo, hlo, hC, hT, hηY, hη0, hY0,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53),
    mul_le_mul_of_nonneg_left hww (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 53) + 11 / 10 * (3 / 2 ^ 53))]

/-- **The last rounding** of a sum within `E ≤ 0.85u·|y|`: within `1.86u·|y|`. -/
theorem p1_last {u η y v r E : ℝ} (hu : u = 1 / 2 ^ 53) (hη0 : 0 ≤ η) (hv : |v - y| ≤ E)
    (hr : |r - v| ≤ u * |v| + η) (hE : E + η ≤ 85 / 100 * u * |y|) :
    |r - y| ≤ 186 / 100 * u * |y| := by
  subst hu
  have hy0 := abs_nonneg y
  have h1 : |v| ≤ |y| + E := by have := abs_sub_abs_le_abs_sub v y; linarith only [this, hv]
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hv
  have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h3 : E ≤ 1 / 100 * |y| := by nlinarith only [hE, hη0, hy0]
  have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have := abs_sub_le r v y
  linarith only [this, hr, hv, h2, h4, hE, hE0, hy0]

/-- **Near `1` with `k = 0`**: `s = lo = 0`, `w = w*`, and the result is the tail `t` on `(w, lo2)`,
`lo2` within `|w|/2^58 + 2^-87` of `D`: within `1.86u·|y|` of `y = log(1 + w) + D`. -/
theorem p1n_real {u η w t P0 φ lo2 D Y : ℝ} (hu : u = 1 / 2 ^ 53) (hη : η ≤ 1 / 2 ^ 1000)
    (hwW : |w| ≤ 1 / 54) (hφ : φ ≤ 1 / 2 ^ 54) (hP : |w * P0 - Real.log (1 + w) / 1| ≤ φ * |w|)
    (hlw : 54 / 55 * |w| ≤ |Real.log (1 + w)|) (hY : Y = Real.log (1 + w) + D)
    (hY28 : 1 / 2 ^ 28 ≤ |Y|) (hD : |D| ≤ 1 / 2 ^ 44) (hlo2' : |lo2 - D| ≤ |w| / 2 ^ 58 + 1 / 2 ^ 87)
    (hlo2b : |lo2| ≤ 1 / 2 ^ 44)
    (ht : |t - (w * P0 + lo2)| ≤ u * |w * P0 + lo2| + (3 * u + 11 / 10 * (3 / 2 ^ 53)) * (w * w) +
      11 / 10 * u * |lo2| + 4 * η) :
    |t - Y| ≤ 186 / 100 * u * |Y| := by
  subst hu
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
  have hφw : φ * |w| ≤ 1 / 2 ^ 54 * (103 / 100 * |Y|) := mul_le_mul hφ hwY hw0 (by norm_num)
  have hww : w * w ≤ 1 / 54 * (103 / 100 * |Y|) := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul hwW hwY hw0 (by norm_num)
  have hηY : η ≤ |Y| / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 28 / 2 ^ 900 := by norm_num
    linarith only [hη, this, hY28]
  have hlo2Y : |lo2| ≤ |Y| / 2 ^ 16 := by
    have : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 28 / 2 ^ 16 := by norm_num
    linarith only [hlo2b, this, hY28]
  have e1 : t - Y = (t - (w * P0 + lo2)) + (w * P0 - Real.log (1 + w)) + (lo2 - D) := by
    rw [hY]; ring
  rw [e1]
  have h1 := abs_add_three (t - (w * P0 + lo2)) (w * P0 - Real.log (1 + w)) (lo2 - D)
  linarith only [h1, ht, hP, hlo2, hφw, hww, hηY, hlo2Y, hY0,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53),
    mul_le_mul_of_nonneg_left hww (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 53) + 11 / 10 * (3 / 2 ^ 53)),
    mul_le_mul_of_nonneg_left hlo2Y (by norm_num : (0 : ℝ) ≤ 11 / 10 * (1 / 2 ^ 53))]

/-- **Within `1.86u` of a target within `|f|/2^56` of `f`**: within `2u·|f|`. -/
theorem p1_close {u r Y f : ℝ} (hu : u = 1 / 2 ^ 53) (hr : |r - Y| ≤ 186 / 100 * u * |Y|)
    (hY : |Y - f| ≤ |f| / 2 ^ 56) : |r - f| ≤ 2 * u * |f| := by
  subst hu
  have hf0 := abs_nonneg f
  have h1 : |Y| ≤ |f| + |f| / 2 ^ 56 := by
    have := abs_sub_abs_le_abs_sub Y f; linarith only [this, hY]
  have := abs_sub_le r Y f
  have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 186 / 100 * (1 / 2 ^ 53))
  linarith only [this, hr, hY, h2, hf0]

end Mathri.Asinh
