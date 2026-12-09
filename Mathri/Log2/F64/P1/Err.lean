/-
The error of the binary64 `p1` kernel of `log2` and `log` (`Mathri.Log2.F64.P1.Fn`) on real
numbers, with `u = 2^-53` and `|w| ≤ 1/54`.

* `lq64_q_real`: `q` by Estrin's scheme, within `3u` of `Q(w) = C1 + C2·w + … + C7·w^6`.
* `lq64_gen_real`: off the intervals near `1`, or with `k ≠ 0`, `|w|/L` and `|w*|/L` are at most
  `0.28·|y|`, and the sum `s + t` is within `0.75u·|y|` of `y` (`Mathri.Log2.p1_sum`).
* `lq64_one_real`: near `1` with `k = 0`, `s = lo = 0`, and the result is `t`, within `1.7u·|y|`.
-/
import Mathri.Log2.P1.Err

namespace Mathri.Log2

set_option exponentiation.threshold 2000

/-- One rounding of `X` within `c·u + η`, from `|X| ≤ B` and `B ≤ c`. -/
theorem rnd_abs {u η x X B : ℝ} (hu : 0 ≤ u) (h : |x - X| ≤ u * |X| + η) (hX : |X| ≤ B) :
    |x - X| ≤ u * B + η :=
  h.trans (by have := mul_le_mul_of_nonneg_left hX hu; linarith only [this])

/-- `|a·b - A·B|` from the errors of `a` and `b`. -/
theorem mul_close {a b A B ea eb BA BB : ℝ} (ha : |a - A| ≤ ea) (hb : |b - B| ≤ eb)
    (hA : |A| ≤ BA) (hB : |b| ≤ BB) : |a * b - A * B| ≤ ea * BB + BA * eb := by
  have e : a * b - A * B = (a - A) * b + A * (b - B) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |a - A| * |b| ≤ ea * BB := mul_le_mul ha hB (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |A| * |b - B| ≤ BA * eb := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
  linarith only [h1, h2]

set_option maxHeartbeats 1000000 in
/-- **Estrin's scheme**: `q = RN(w4·b1 + b2)`, `b1 = RN(w2·C7 + a3)`, `b2 = RN(w2·a2 + a1)`,
`aᵢ = RN(w·C(2i) + C(2i-1))`, `w2 = RN(w·w)`, `w4 = RN(w2·w2)`. -/
theorem lq64_q_real {u η w w2 w4 c1 c2 c3 c4 c5 c6 c7 a1 a2 a3 b1 b2 q : ℝ} (hu : u = 1 / 2 ^ 53)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 1000) (hw : |w| ≤ 1 / 54)
    (hc1 : |c1| ≤ 3 / 4) (hc2 : |c2| ≤ 1 / 2) (hc3 : |c3| ≤ 3 / 8) (hc4 : |c4| ≤ 3 / 10)
    (hc5 : |c5| ≤ 1 / 4) (hc6 : |c6| ≤ 1 / 4) (hc7 : |c7| ≤ 1 / 4)
    (ha1 : |a1 - (w * c2 + c1)| ≤ u * |w * c2 + c1| + η)
    (ha2 : |a2 - (w * c4 + c3)| ≤ u * |w * c4 + c3| + η)
    (ha3 : |a3 - (w * c6 + c5)| ≤ u * |w * c6 + c5| + η)
    (hw2 : |w2 - w * w| ≤ u * |w * w| + η) (hw4 : |w4 - w2 * w2| ≤ u * |w2 * w2| + η)
    (hb1 : |b1 - (w2 * c7 + a3)| ≤ u * |w2 * c7 + a3| + η)
    (hb2 : |b2 - (w2 * a2 + a1)| ≤ u * |w2 * a2 + a1| + η)
    (hq : |q - (w4 * b1 + b2)| ≤ u * |w4 * b1 + b2| + η) :
    |q - (c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * (c6 + w * c7))))))| ≤ 3 / 2 ^ 53 ∧
      |c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * (c6 + w * c7)))))| ≤ 1 := by
  subst hu
  have hw0 := abs_nonneg w
  -- the exact values and their bounds
  have bwc : ∀ {c B : ℝ}, |c| ≤ B → |w * c| ≤ B / 54 := fun {c B} h => by
    rw [abs_mul]; have := mul_le_mul hw h (abs_nonneg _) (by norm_num); linarith only [this]
  have hA1 : |w * c2 + c1| ≤ 76 / 100 := by
    have := abs_add_le (w * c2) c1; have := bwc hc2; linarith
  have hA2 : |w * c4 + c3| ≤ 39 / 100 := by
    have := abs_add_le (w * c4) c3; have := bwc hc4; linarith
  have hA3 : |w * c6 + c5| ≤ 26 / 100 := by
    have := abs_add_le (w * c6) c5; have := bwc hc6; linarith
  have hww : |w * w| ≤ 1 / 2916 := by
    rw [abs_mul]; have := mul_le_mul hw hw hw0 (by norm_num); linarith only [this]
  -- the roundings, in absolute terms
  have e1 := rnd_abs (by norm_num) ha1 hA1
  have e2 := rnd_abs (by norm_num) ha2 hA2
  have e3 := rnd_abs (by norm_num) ha3 hA3
  have ew2 := rnd_abs (by norm_num) hw2 hww
  have hW2 : |w2| ≤ 1 / 2900 := by
    have := abs_sub_abs_le_abs_sub w2 (w * w); linarith only [this, ew2, hww, hη]
  have hW22 : |w2 * w2| ≤ 1 / 2900 ^ 2 := by
    rw [abs_mul]; have := mul_le_mul hW2 hW2 (abs_nonneg _) (by norm_num); linarith only [this]
  have ew4 := rnd_abs (by norm_num) hw4 hW22
  -- `w4` against `w⁴`
  have ew4' : |w4 - w * w * (w * w)| ≤ 1 / 2 ^ 53 / 10 ^ 6 + 2 * η := by
    have hm := mul_close ew2 ew2 hww hW2
    have := abs_sub_le w4 (w2 * w2) (w * w * (w * w))
    have h1 : (1 / 2 ^ 53 * (1 / 2916) + η) * (1 / 2900) + 1 / 2916 * (1 / 2 ^ 53 * (1 / 2916) + η) ≤
        1 / 2 ^ 53 / 2 * 10 ^ (-6 : ℤ) + η / 1000 := by
      rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 by norm_num]; linarith only [hη0]
    rw [show (10 : ℝ) ^ (-6 : ℤ) = 1 / 10 ^ 6 by norm_num] at h1
    linarith only [this, ew4, hm, h1, hη0]
  -- `b1`
  have hB1x : |w2 * c7 + a3 - (w * w * c7 + (w * c6 + c5))| ≤
      (1 / 2 ^ 53 * (1 / 2916) + η) * (1 / 4) + (1 / 2 ^ 53 * (26 / 100) + η) := by
    have e : w2 * c7 + a3 - (w * w * c7 + (w * c6 + c5)) = (w2 - w * w) * c7 + (a3 - (w * c6 + c5)) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    have := mul_le_mul ew2 hc7 (abs_nonneg _) (by positivity); linarith only [this, e3]
  have hB1 : |w * w * c7 + (w * c6 + c5)| ≤ 27 / 100 := by
    have := abs_add_le (w * w * c7) (w * c6 + c5)
    have h7 : |w * w * c7| ≤ 1 / 2916 * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul hww hc7 (abs_nonneg _) (by norm_num)
    linarith only [this, h7, hA3]
  have hb1a : |w2 * c7 + a3| ≤ 28 / 100 := by
    have := abs_sub_abs_le_abs_sub (w2 * c7 + a3) (w * w * c7 + (w * c6 + c5))
    linarith only [this, hB1x, hB1, hη]
  have eb1 := rnd_abs (by norm_num) hb1 hb1a
  have eB1 : |b1 - (w * w * c7 + (w * c6 + c5))| ≤ 6 / 10 / 2 ^ 53 + 3 * η := by
    have := abs_sub_le b1 (w2 * c7 + a3) (w * w * c7 + (w * c6 + c5))
    linarith only [this, eb1, hB1x, hη0]
  have hb1b : |b1| ≤ 3 / 10 := by
    have := abs_sub_abs_le_abs_sub b1 (w * w * c7 + (w * c6 + c5)); linarith only [this, eB1, hB1, hη]
  -- `b2`
  have hA2w : |w2 * a2 - w * w * (w * c4 + c3)| ≤ (1 / 2 ^ 53 * (1 / 2916) + η) * (4 / 10) +
      1 / 2916 * (1 / 2 ^ 53 * (39 / 100) + η) := by
    have ha2b : |a2| ≤ 4 / 10 := by
      have := abs_sub_abs_le_abs_sub a2 (w * c4 + c3); linarith only [this, e2, hA2, hη]
    exact mul_close ew2 e2 hww ha2b
  have hB2x : |w2 * a2 + a1 - (w * w * (w * c4 + c3) + (w * c2 + c1))| ≤
      (1 / 2 ^ 53 * (1 / 2916) + η) * (4 / 10) + 1 / 2916 * (1 / 2 ^ 53 * (39 / 100) + η) +
        (1 / 2 ^ 53 * (76 / 100) + η) := by
    have e : w2 * a2 + a1 - (w * w * (w * c4 + c3) + (w * c2 + c1)) =
        (w2 * a2 - w * w * (w * c4 + c3)) + (a1 - (w * c2 + c1)) := by ring
    rw [e]; have := abs_add_le (w2 * a2 - w * w * (w * c4 + c3)) (a1 - (w * c2 + c1))
    linarith only [this, hA2w, e1]
  have hB2 : |w * w * (w * c4 + c3) + (w * c2 + c1)| ≤ 761 / 1000 := by
    have := abs_add_le (w * w * (w * c4 + c3)) (w * c2 + c1)
    have h7 : |w * w * (w * c4 + c3)| ≤ 1 / 2916 * (39 / 100) := by
      rw [abs_mul]; exact mul_le_mul hww hA2 (abs_nonneg _) (by norm_num)
    linarith only [this, h7, hA1]
  have hb2a : |w2 * a2 + a1| ≤ 762 / 1000 := by
    have := abs_sub_abs_le_abs_sub (w2 * a2 + a1) (w * w * (w * c4 + c3) + (w * c2 + c1))
    linarith only [this, hB2x, hB2, hη]
  have eb2 := rnd_abs (by norm_num) hb2 hb2a
  have eB2 : |b2 - (w * w * (w * c4 + c3) + (w * c2 + c1))| ≤ 153 / 100 / 2 ^ 53 + 5 * η := by
    have := abs_sub_le b2 (w2 * a2 + a1) (w * w * (w * c4 + c3) + (w * c2 + c1))
    linarith only [this, eb2, hB2x, hη0]
  have hb2b : |b2| ≤ 77 / 100 := by
    have := abs_sub_abs_le_abs_sub b2 (w * w * (w * c4 + c3) + (w * c2 + c1))
    linarith only [this, eB2, hB2, hη]
  -- `q`
  set Q := c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * (c6 + w * c7))))) with hQd
  have eQ : Q = w * w * (w * w) * (w * w * c7 + (w * c6 + c5)) +
      (w * w * (w * c4 + c3) + (w * c2 + c1)) := by rw [hQd]; ring
  have hW4e : |w * w * (w * w)| ≤ 1 / 2916 ^ 2 := by
    rw [abs_mul]; have := mul_le_mul hww hww (abs_nonneg _) (by norm_num); linarith only [this]
  have hQx : |w4 * b1 + b2 - Q| ≤ (1 / 2 ^ 53 / 10 ^ 6 + 2 * η) * (3 / 10) +
      1 / 2916 ^ 2 * (6 / 10 / 2 ^ 53 + 3 * η) + (153 / 100 / 2 ^ 53 + 5 * η) := by
    have hm := mul_close ew4' eB1 hW4e hb1b
    rw [eQ]
    have e : w4 * b1 + b2 - (w * w * (w * w) * (w * w * c7 + (w * c6 + c5)) +
        (w * w * (w * c4 + c3) + (w * c2 + c1))) =
        (w4 * b1 - w * w * (w * w) * (w * w * c7 + (w * c6 + c5))) +
          (b2 - (w * w * (w * c4 + c3) + (w * c2 + c1))) := by ring
    rw [e]
    have := abs_add_le (w4 * b1 - w * w * (w * w) * (w * w * c7 + (w * c6 + c5)))
      (b2 - (w * w * (w * c4 + c3) + (w * c2 + c1)))
    linarith only [this, hm, eB2]
  have hQ : |Q| ≤ 762 / 1000 := by
    rw [eQ]
    have := abs_add_le (w * w * (w * w) * (w * w * c7 + (w * c6 + c5)))
      (w * w * (w * c4 + c3) + (w * c2 + c1))
    have h7 : |w * w * (w * w) * (w * w * c7 + (w * c6 + c5))| ≤ 1 / 2916 ^ 2 * (27 / 100) := by
      rw [abs_mul]; exact mul_le_mul hW4e hB1 (abs_nonneg _) (by norm_num)
    linarith only [this, h7, hB2]
  have hqa : |w4 * b1 + b2| ≤ 763 / 1000 := by
    have := abs_sub_abs_le_abs_sub (w4 * b1 + b2) Q; linarith only [this, hQx, hQ, hη]
  have eq := rnd_abs (by norm_num) hq hqa
  refine ⟨?_, by linarith only [hQ]⟩
  have := abs_sub_le q (w4 * b1 + b2) Q
  linarith only [this, eq, hQx, hη, hη0]

/-- **The general case**: with `|w|/L` and `|w*|/L` at most `0.28·|y|`, the sum is within
`0.99u·|y|` of `y`, its error terms and the last rounding's `η` included. -/
theorem lq64_gen_real {u η L Y w ws lo kcl εC εT P0 φ : ℝ} (hu : u = 1 / 2 ^ 53) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2 ^ 1000) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hY : 1 / 128 ≤ |Y|)
    (hw : |w| / L ≤ 28 / 100 * |Y|) (hws : |ws| / L ≤ 28 / 100 * |Y|) (hwW : |w| ≤ 1 / 54)
    (hkcl : |kcl| ≤ |Y| / 2 ^ 30) (hlo : |lo| ≤ |Y| / 2 ^ 29) (hC : εC ≤ |Y| / 2 ^ 85)
    (hT : εT ≤ |Y| / 2 ^ 85) (hφ : φ ≤ 1 / 2 ^ 54)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : |Real.log (1 + w)| ≤ |w| / (1 - 1 / 54)) :
    εC + εT + (u * |kcl| + η) + (u * |w * P0 + lo| + (3 * u + 11 / 10 * (3 / 2 ^ 53)) * (w * w) +
      11 / 10 * u * |lo| + 4 * η) + φ * |w| + (u * |ws| + η) / (1 - 1 / 54) / L + η ≤
        99 / 100 * u * |Y| := by
  subst hu
  have hL0 : 0 < L := by linarith only [hL]
  have hY0 := abs_nonneg Y
  have hw0 := abs_nonneg w
  -- `|w| ≤ |w|/L`
  have hwL : |w| ≤ |w| / L := by rw [le_div_iff₀ hL0]; nlinarith only [hw0, hL1]
  have hlogL : |Real.log (1 + w) / L| ≤ 54 / 53 * (|w| / L) := by
    rw [abs_div, abs_of_pos hL0]
    have : |Real.log (1 + w)| / L ≤ |w| / (1 - 1 / 54) / L := div_le_div_of_nonneg_right hlw hL0.le
    have e : |w| / (1 - 1 / 54) / L = 54 / 53 * (|w| / L) := by field_simp; ring
    linarith only [this, e]
  have hwP : |w * P0 + lo| ≤ 54 / 53 * (|w| / L) + φ * |w| + |lo| := by
    have := abs_add_le (w * P0) lo
    have h2 := abs_sub_abs_le_abs_sub (w * P0) (Real.log (1 + w) / L)
    linarith only [this, h2, hP, hlogL]
  have hφw : φ * |w| ≤ 1 / 2 ^ 54 * (28 / 100 * |Y|) := by
    have := mul_le_mul hφ (hwL.trans hw) hw0 (by norm_num); exact this
  have hww : w * w ≤ 1 / 54 * (28 / 100 * |Y|) := by
    have h1 : w * w = |w| * |w| := (abs_mul_abs_self w).symm
    rw [h1]; exact mul_le_mul hwW (hwL.trans hw) hw0 (by norm_num)
  have hwsL : (1 / 2 ^ 53 * |ws| + η) / (1 - 1 / 54) / L =
      54 / 53 * (1 / 2 ^ 53 * (|ws| / L)) + 54 / 53 * (η / L) := by field_simp; ring
  have hηL : η / L ≤ η * (100 / 69) := by
    rw [div_le_iff₀ hL0]; nlinarith only [hη0, hL]
  have hηY : η ≤ |Y| / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 128 / 2 ^ 900 := by norm_num
    linarith only [hη, this, hY]
  rw [hwsL]
  have hlo0 := abs_nonneg lo
  linarith only [hwP, hφw, hww, hws, hw, hkcl, hlo, hC, hT, hηL, hηY, hη0, hY0,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53),
    mul_le_mul_of_nonneg_left hww (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 53) + 11 / 10 * (3 / 2 ^ 53))]

/-- **Near `1` with `k = 0`**: `s = lo = 0`, `w = w*`, and the result is `t`, within `2u·|y|` of
`y = log(1 + w)/L`. -/
theorem lq64_one_real {u η L w t P0 φ : ℝ} (hu : u = 1 / 2 ^ 53)
    (hη : η ≤ 1 / 2 ^ 1000) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hwW : |w| ≤ 1 / 54)
    (hw53 : 1 / 2 ^ 53 ≤ |w|) (hφ : φ ≤ 1 / 2 ^ 54)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : 54 / 55 * |w| ≤ |Real.log (1 + w)|)
    (ht : |t - (w * P0 + 0)| ≤ u * |w * P0 + 0| + (3 * u + 11 / 10 * (3 / 2 ^ 53)) * (w * w) +
      11 / 10 * u * |(0 : ℝ)| + 4 * η) :
    |t - Real.log (1 + w) / L| ≤ 2 * u * |Real.log (1 + w) / L| := by
  subst hu
  have hL0 : 0 < L := by linarith only [hL]
  set Y := Real.log (1 + w) / L with hYd
  have hw0 := abs_nonneg w
  have hYw : 54 / 55 * |w| ≤ |Y| := by
    rw [hYd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have : 54 / 55 * |w| * L ≤ 54 / 55 * |w| := by nlinarith only [hw0, hL1]
    linarith only [this, hlw]
  simp only [add_zero, abs_zero, mul_zero] at ht
  have hwP : |w * P0| ≤ |Y| + φ * |w| := by
    have := abs_sub_abs_le_abs_sub (w * P0) Y; linarith only [this, hP]
  have hφw : φ * |w| ≤ 1 / 2 ^ 54 * |w| := mul_le_mul_of_nonneg_right hφ hw0
  have hww : w * w ≤ 1 / 54 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hηw : η ≤ |w| / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 / 2 ^ 900 := by norm_num
    linarith only [hη, this, hw53]
  have := abs_sub_le t (w * P0) Y
  have h1 := mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h2 := mul_le_mul_of_nonneg_left hww (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 53) + 11 / 10 * (3 / 2 ^ 53))
  linarith only [this, ht, hP, h1, h2, hφw, hηw, hYw, hw0]

end Mathri.Log2
