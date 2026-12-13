/-
The error of the binary32 `p1` kernel of `log2f` and `logf` (`Mathri.Log2.F32.P1.Fn`) on real
numbers, with `u = 2^-24` and `w ∈ [-9/512, 5/256]`.

* `lq32_q_real`: `q` by Horner's scheme, within `u` of `Q(w) = C1 + C2·w + C3·w²`.
* `lq32_gen_real`: off the intervals near `1`, or with `k ≠ 0`, `|w|/L` and `|w*|/L` are at most
  `0.23·|y|`, and the sum `s + t` is within `0.99u·|y|` of `y` (`Mathri.Log2.p1_sum`).
* `lq32_one_real`: near `1` with `k = 0`, `s = lo = 0`, and the result is `t`, within `2u·|y|`.
* `abs_log_far32`, `abs_log_one_add_ge32`, `abs_log_one_add_le32`: `|log z|` away from `1`, and
  `|log(1 + w)|` against `|w|`.
-/
module

public import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

/-- **Horner's scheme**: `q = RN(w·a + C1)`, `a = RN(w·C3 + C2)`. -/
theorem lq32_q_real {u η w c1 c2 c3 a q : ℝ} (hu : u = 1 / 2 ^ 24) (hη : η ≤ 1 / 2 ^ 140)
    (hw : |w| ≤ 5 / 256) (hc1 : |c1| ≤ 3 / 4) (hc2 : |c2| ≤ 1 / 2)
    (hc3 : |c3| ≤ 3 / 8) (ha : |a - (w * c3 + c2)| ≤ u * |w * c3 + c2| + η)
    (hq : |q - (w * a + c1)| ≤ u * |w * a + c1| + η) :
    |q - (c1 + w * (c2 + w * c3))| ≤ 1 / 2 ^ 24 ∧ |c1 + w * (c2 + w * c3)| ≤ 1 := by
  subst hu
  have hw0 := abs_nonneg w
  have hA : |w * c3 + c2| ≤ 51 / 100 := by
    have := abs_add_le (w * c3) c2
    rw [abs_mul] at this
    have := mul_le_mul hw hc3 (abs_nonneg _) (by norm_num)
    linarith only [this, hc2, abs_add_le (w * c3) c2, abs_mul w c3]
  have ea := rnd_abs (by norm_num) ha hA
  -- `w·a + C1` against `Q`
  have e1 : |w * a + c1 - (c1 + w * (c2 + w * c3))| ≤ 5 / 256 * (1 / 2 ^ 24 * (51 / 100) + η) := by
    rw [show w * a + c1 - (c1 + w * (c2 + w * c3)) = w * (a - (w * c3 + c2)) by ring, abs_mul]
    exact mul_le_mul hw ea (abs_nonneg _) (by norm_num)
  have hQ : |c1 + w * (c2 + w * c3)| ≤ 76 / 100 := by
    have := abs_add_le c1 (w * (c2 + w * c3))
    rw [abs_mul] at this
    have h2 : |c2 + w * c3| ≤ 51 / 100 := by rw [add_comm]; exact hA
    have := mul_le_mul hw h2 (abs_nonneg _) (by norm_num)
    linarith only [this, hc1, abs_add_le c1 (w * (c2 + w * c3)), abs_mul w (c2 + w * c3)]
  have hX : |w * a + c1| ≤ 77 / 100 := by
    have := abs_sub_abs_le_abs_sub (w * a + c1) (c1 + w * (c2 + w * c3))
    linarith only [this, e1, hQ, hη]
  have eq := rnd_abs (by norm_num) hq hX
  refine ⟨?_, by linarith only [hQ]⟩
  have := abs_sub_le q (w * a + c1) (c1 + w * (c2 + w * c3))
  linarith only [this, eq, e1, hη]

/-- **The general case**: with `|w|/L` and `|w*|/L` at most `0.23·|y|`, the sum is within
`0.99u·|y|` of `y`, its error terms and the last rounding's `η` included. -/
theorem lq32_gen_real {u η L Y w ws lo kcl εC εT P0 φ : ℝ} (hu : u = 1 / 2 ^ 24) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2 ^ 140) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hY : 1 / 58 ≤ |Y|)
    (hw : |w| / L ≤ 23 / 100 * |Y|) (hws : |ws| / L ≤ 23 / 100 * |Y|) (hwW : |w| ≤ 5 / 256)
    (hkcl : |kcl| ≤ |Y| / 2 ^ 9) (hlo : |lo| ≤ |Y| / 2 ^ 8) (hC : εC ≤ |Y| / 2 ^ 36)
    (hT : εT ≤ |Y| / 2 ^ 30) (hφ : φ ≤ 1 / 2 ^ 25)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : |Real.log (1 + w)| ≤ |w| / (1 - 5 / 256)) :
    εC + εT + (u * |kcl| + η) + (u * |w * P0 + lo| + (3 * u + 11 / 10 * (1 / 2 ^ 24)) * (w * w) +
      11 / 10 * u * |lo| + 4 * η) + φ * |w| + (u * |ws| + η) / (1 - 5 / 256) / L + η ≤
        99 / 100 * u * |Y| := by
  subst hu
  have hL0 : 0 < L := by linarith only [hL]
  have hY0 := abs_nonneg Y
  have hw0 := abs_nonneg w
  have hwL : |w| ≤ |w| / L := by rw [le_div_iff₀ hL0]; nlinarith only [hw0, hL1]
  have hlogL : |Real.log (1 + w) / L| ≤ 256 / 251 * (|w| / L) := by
    rw [abs_div, abs_of_pos hL0]
    have : |Real.log (1 + w)| / L ≤ |w| / (1 - 5 / 256) / L := div_le_div_of_nonneg_right hlw hL0.le
    have e : |w| / (1 - 5 / 256) / L = 256 / 251 * (|w| / L) := by field_simp; ring
    linarith only [this, e]
  have hwP : |w * P0 + lo| ≤ 256 / 251 * (|w| / L) + φ * |w| + |lo| := by
    have := abs_add_le (w * P0) lo
    have h2 := abs_sub_abs_le_abs_sub (w * P0) (Real.log (1 + w) / L)
    linarith only [this, h2, hP, hlogL]
  have hφw : φ * |w| ≤ 1 / 2 ^ 25 * (23 / 100 * |Y|) :=
    mul_le_mul hφ (hwL.trans hw) hw0 (by norm_num)
  have hww : w * w ≤ 5 / 256 * (23 / 100 * |Y|) := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul hwW (hwL.trans hw) hw0 (by norm_num)
  have hwsL : (1 / 2 ^ 24 * |ws| + η) / (1 - 5 / 256) / L =
      256 / 251 * (1 / 2 ^ 24 * (|ws| / L)) + 256 / 251 * (η / L) := by field_simp; ring
  have hηL : η / L ≤ η * (100 / 69) := by
    rw [div_le_iff₀ hL0]; nlinarith only [hη0, hL]
  have hηY : η ≤ |Y| / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 140 ≤ 1 / 58 / 2 ^ 100 := by norm_num
    linarith only [hη, this, hY]
  rw [hwsL]
  have hlo0 := abs_nonneg lo
  linarith only [hwP, hφw, hww, hws, hw, hkcl, hlo, hC, hT, hηL, hηY, hη0, hY0,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24),
    mul_le_mul_of_nonneg_left hww
      (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 24) + 11 / 10 * (1 / 2 ^ 24))]

/-- **Near `1` with `k = 0`**: `s = lo = 0`, `w = w*`, and the result is `t`, within `2u·|y|` of
`y = log(1 + w)/L`. -/
theorem lq32_one_real {u η L w t P0 φ : ℝ} (hu : u = 1 / 2 ^ 24) (hη : η ≤ 1 / 2 ^ 140)
    (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hwW : |w| ≤ 5 / 256) (hw24 : 1 / 2 ^ 24 ≤ |w|)
    (hφ : φ ≤ 1 / 2 ^ 25) (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : 98 / 100 * |w| ≤ |Real.log (1 + w)|)
    (ht : |t - (w * P0 + 0)| ≤ u * |w * P0 + 0| + (3 * u + 11 / 10 * (1 / 2 ^ 24)) * (w * w) +
      11 / 10 * u * |(0 : ℝ)| + 4 * η) :
    |t - Real.log (1 + w) / L| ≤ 2 * u * |Real.log (1 + w) / L| := by
  subst hu
  have hL0 : 0 < L := by linarith only [hL]
  set Y := Real.log (1 + w) / L with hYd
  have hw0 := abs_nonneg w
  have hYw : 98 / 100 * |w| ≤ |Y| := by
    rw [hYd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have : 98 / 100 * |w| * L ≤ 98 / 100 * |w| := by nlinarith only [hw0, hL1]
    linarith only [this, hlw]
  simp only [add_zero, abs_zero, mul_zero] at ht
  have hwP : |w * P0| ≤ |Y| + φ * |w| := by
    have := abs_sub_abs_le_abs_sub (w * P0) Y; linarith only [this, hP]
  have hφw : φ * |w| ≤ 1 / 2 ^ 25 * |w| := mul_le_mul_of_nonneg_right hφ hw0
  have hww : w * w ≤ 5 / 256 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hηw : η ≤ |w| / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 140 ≤ 1 / 2 ^ 24 / 2 ^ 100 := by norm_num
    linarith only [hη, this, hw24]
  have := abs_sub_le t (w * P0) Y
  have h1 := mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  have h2 := mul_le_mul_of_nonneg_left hww
    (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 24) + 11 / 10 * (1 / 2 ^ 24))
  linarith only [this, ht, hP, h1, h2, hφw, hηw, hYw, hw0]

/-- `|log z|` at least `1/58` at `1/57` or more from `1`. -/
theorem abs_log_far32 {z : ℝ} (h0 : 0 < z) (h : z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z) :
    1 / 58 ≤ |Real.log z| := by
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds h0
  rcases h with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · have : 1 / z ≤ 57 / 58 := by rw [div_le_iff₀ h0]; nlinarith
    rw [abs_of_pos (by linarith)]
    linarith

/-- `|log(1 + w)|` at least `0.98·|w|` for `|w| ≤ 5/256`. -/
theorem abs_log_one_add_ge32 {w : ℝ} (hw : |w| ≤ 5 / 256) :
    98 / 100 * |w| ≤ |Real.log (1 + w)| := by
  obtain ⟨n1, n2⟩ := abs_le.1 hw
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds (by linarith : (0 : ℝ) < 1 + w)
  rcases le_or_gt 0 w with h | h
  · have e : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
    rw [e] at l1
    have : 98 / 100 * w ≤ w / (1 + w) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [abs_of_nonneg h]; exact this.trans (l1.trans (le_abs_self _))
  · rw [abs_of_neg h, abs_of_nonpos (by linarith : Real.log (1 + w) ≤ 0)]
    linarith

/-- `|log(1 + w)|` at most `|w|/(1 - 5/256)` for `|w| ≤ 5/256`. -/
theorem abs_log_one_add_le32 {w : ℝ} (hw : |w| ≤ 5 / 256) :
    |Real.log (1 + w)| ≤ |w| / (1 - 5 / 256) := by
  have := log_one_add_sub (a := w) (b := 0) hw (by norm_num) (by norm_num)
  simpa using this

end Mathri.Log2
