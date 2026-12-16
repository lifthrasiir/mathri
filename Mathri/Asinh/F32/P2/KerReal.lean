/-
The error of the binary32 kernel of `asinhf_p2`, `acoshf_p2` and `atanhf_p2`
(`Mathri.Asinh.a2Ker`) on real numbers, with `u = 2^-24`: the kernel of `logf_p1`
(`Mathri.Log2.F32.P1.Err`) with the low part `vl` of its argument added to `lo` as
`c·(1 - w) ≈ log(1 + c/(1 + w*))`, `c ≈ vl·2^-k·R`.

* `log_one_add_ge`: `log(1 + x) ≥ 2x/(2 + x)` for `x ≥ 0` (the first term of
  `Real.hasSum_log_one_add_inv`).
* `a2_corr`: `log(1 + c/(1 + w*))` against `c·(1 - w*)`.
* `a2_gen_real`: `Mathri.Log2.lq32_gen_real` with room for the low part: `|y| ≥ 1/60`, `|w|/L` and
  `|w*|/L` at most `0.24·|y|`, the table term up to `|y|/2^27`.
* `a2_one_real`: near `1` with `k = 0`, `s = 0`, `w = w* ≥ 2^-14`, and the result is
  `t ≈ w·P(w) + c·(1 - w)`, within `2u·y`.
-/
module

public import Mathri.Log2.F32.P1.Err
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Asinh

/-- `log(1 + x) ≥ 2x/(2 + x)` for `x ≥ 0`. -/
theorem log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1 + x) := by
  rcases hx.lt_or_eq with hx | hx
  · have h := Real.hasSum_log_one_add_inv (inv_pos.2 hx)
    rw [inv_inv] at h
    have h0 := le_hasSum h 0 (fun j _ => by positivity)
    have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * x⁻¹ + 1)) ^ (2 * 0 + 1) =
        2 * x / (2 + x) := by
      rw [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one]
      field_simp
    rw [e] at h0
    exact h0
  · subst hx; simp

/-- `|log(1 + ε) - ε| ≤ 2ε²` for `|ε| ≤ 1/2`. -/
theorem log_one_add_sub_self {ε : ℝ} (h : |ε| ≤ 1 / 2) : |Real.log (1 + ε) - ε| ≤ 2 * ε ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds (by linarith : (0 : ℝ) < 1 + ε)
  have hne : 1 + ε ≠ 0 := (by linarith : (0 : ℝ) < 1 + ε).ne'
  have e : 1 - 1 / (1 + ε) = ε - ε ^ 2 / (1 + ε) := by field_simp; ring
  have hq : ε ^ 2 / (1 + ε) ≤ 2 * ε ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ε]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg ε]

/-- **The low part**: `log(1 + c/(1 + w))` within `|c|·w² + 2·(c/(1 + w))²` of `c·(1 - w)`. -/
theorem a2_corr {c w : ℝ} (hw : |w| ≤ 1 / 32) (hc : |c| ≤ 1 / 4) :
    |Real.log (1 + c / (1 + w)) - c * (1 - w)| ≤ |c| * w ^ 2 * (32 / 31) + 2 * (c / (1 + w)) ^ 2 := by
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have hw1 : 0 < 1 + w := by linarith
  have hε : |c / (1 + w)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hw1, div_le_iff₀ hw1]; linarith
  have h1 := log_one_add_sub_self hε
  have e : c / (1 + w) - c * (1 - w) = c * w ^ 2 / (1 + w) := by field_simp; ring
  have h2 : |c * w ^ 2 / (1 + w)| ≤ |c| * w ^ 2 * (32 / 31) := by
    rw [abs_div, abs_mul, abs_of_pos hw1, abs_of_nonneg (sq_nonneg w), div_le_iff₀ hw1]
    have := mul_nonneg (abs_nonneg c) (sq_nonneg w)
    nlinarith
  have := abs_add_le (Real.log (1 + c / (1 + w)) - c / (1 + w)) (c / (1 + w) - c * (1 - w))
  rw [e] at this
  rw [show Real.log (1 + c / (1 + w)) - c / (1 + w) + c * w ^ 2 / (1 + w) =
    Real.log (1 + c / (1 + w)) - c * (1 - w) by rw [← e]; ring] at this
  linarith

/-- **The general case** (`Mathri.Log2.lq32_gen_real` with wider bounds): with `|w|/L` and
`|w*|/L` at most `0.24·|y|`, the sum is within `0.99u·|y|` of `y`. -/
theorem a2_gen_real {u η L Y w ws lo kcl εC εT P0 φ : ℝ} (hu : u = 1 / 2 ^ 24) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2 ^ 140) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hY : 1 / 60 ≤ |Y|)
    (hw : |w| / L ≤ 24 / 100 * |Y|) (hws : |ws| / L ≤ 24 / 100 * |Y|) (hwW : |w| ≤ 5 / 256)
    (hkcl : |kcl| ≤ |Y| / 2 ^ 9) (hlo : |lo| ≤ |Y| / 2 ^ 8) (hC : εC ≤ |Y| / 2 ^ 36)
    (hT : εT ≤ |Y| / 2 ^ 27) (hφ : φ ≤ 1 / 2 ^ 25)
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
  have hφw : φ * |w| ≤ 1 / 2 ^ 25 * (24 / 100 * |Y|) :=
    mul_le_mul hφ (hwL.trans hw) hw0 (by norm_num)
  have hww : w * w ≤ 5 / 256 * (24 / 100 * |Y|) := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul hwW (hwL.trans hw) hw0 (by norm_num)
  have hwsL : (1 / 2 ^ 24 * |ws| + η) / (1 - 5 / 256) / L =
      256 / 251 * (1 / 2 ^ 24 * (|ws| / L)) + 256 / 251 * (η / L) := by field_simp; ring
  have hηL : η / L ≤ η * (100 / 69) := by
    rw [div_le_iff₀ hL0]; nlinarith only [hη0, hL]
  have hηY : η ≤ |Y| / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 140 ≤ 1 / 60 / 2 ^ 100 := by norm_num
    linarith only [hη, this, hY]
  rw [hwsL]
  have hlo0 := abs_nonneg lo
  linarith only [hwP, hφw, hww, hws, hw, hkcl, hlo, hC, hT, hηL, hηY, hη0, hY0,
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24),
    mul_le_mul_of_nonneg_left hww
      (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 24) + 11 / 10 * (1 / 2 ^ 24))]

/-- **Near `1` with `k = 0`**: `s = lo = 0`, `w = w*`, and the result is
`t ≈ w·P(w) + lo2`, `lo2 ≈ c·(1 - w)`, within `2u·y` of `y = log(1 + w) + log(1 + c/(1 + w))`. -/
theorem a2_one_real {u η w c t lo2 P0 φ Elo : ℝ} (hu : u = 1 / 2 ^ 24) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2 ^ 140) (hw0 : 1 / 2 ^ 14 ≤ w) (hwW : w ≤ 5 / 256) (hc : |c| ≤ 1 / 2 ^ 22)
    (hφ : φ ≤ 1 / 2 ^ 25) (hP : |w * P0 - Real.log (1 + w)| ≤ φ * |w|)
    (hlo2 : |lo2 - c * (1 - w)| ≤ Elo) (hElo : Elo ≤ 1 / 2 ^ 43)
    (ht : |t - (w * P0 + lo2)| ≤ u * |w * P0 + lo2| + (3 * u + 11 / 10 * (1 / 2 ^ 24)) * (w * w) +
      11 / 10 * u * |lo2| + 4 * η) :
    0 < Real.log (1 + w) + Real.log (1 + c / (1 + w)) ∧
      |t - (Real.log (1 + w) + Real.log (1 + c / (1 + w)))| ≤
        2 * u * (Real.log (1 + w) + Real.log (1 + c / (1 + w))) := by
  subst hu
  have hwa : |w| = w := abs_of_nonneg (by linarith only [hw0])
  rw [hwa] at hP
  -- `log(1 + w)` between `0.98·w` and `w`
  have hlw1 : 98 / 100 * w ≤ Real.log (1 + w) := by
    have := Mathri.Log2.abs_log_one_add_ge32 (w := w) (by rw [hwa]; exact hwW)
    rw [hwa, abs_of_nonneg (Real.log_nonneg (by linarith only [hw0]))] at this; exact this
  have hlw2 : Real.log (1 + w) ≤ w := by
    have := (Mathri.Real.log_bounds (by linarith only [hw0] : (0 : ℝ) < 1 + w)).2; linarith only [this]
  -- the low part
  have hcw := a2_corr (c := c) (w := w) (by rw [hwa]; linarith only [hwW])
    (by linarith only [hc])
  have hw1 : 0 < 1 + w := by linarith only [hw0]
  have hε : |c / (1 + w)| ≤ 1 / 2 ^ 22 := by
    rw [abs_div, abs_of_pos hw1, div_le_iff₀ hw1]; nlinarith only [hc, hw0, abs_nonneg c]
  have hε2 : (c / (1 + w)) ^ 2 ≤ 1 / 2 ^ 44 := by
    rw [← sq_abs]; have := abs_nonneg (c / (1 + w)); nlinarith only [hε, this]
  have hcw2 : |c| * w ^ 2 * (32 / 31) ≤ 1 / 2 ^ 22 * (5 / 256) * w * (32 / 31) := by
    have h1 : |c| * w ≤ 1 / 2 ^ 22 * (5 / 256) := mul_le_mul hc hwW (by linarith only [hw0])
      (by norm_num)
    have : |c| * w ^ 2 = (|c| * w) * w := by ring
    rw [this]; nlinarith only [h1, hw0]
  have hc1 : |c * (1 - w)| ≤ 1 / 2 ^ 22 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hwW] : (0 : ℝ) ≤ 1 - w)]
    nlinarith only [hc, abs_nonneg c, hw0, hwW]
  have hlo2b : |lo2| ≤ 1 / 2 ^ 21 := by
    have := abs_sub_abs_le_abs_sub lo2 (c * (1 - w)); linarith only [this, hlo2, hElo, hc1]
  set Lc := Real.log (1 + c / (1 + w)) with hLc
  have hLcb : |Lc - c * (1 - w)| ≤ 1 / 2 ^ 22 * (5 / 256) * w * (32 / 31) + 2 / 2 ^ 44 := by
    linarith only [hcw, hcw2, hε2]
  have hLc1 : |Lc| ≤ 1 / 2 ^ 21 := by
    have := abs_sub_abs_le_abs_sub Lc (c * (1 - w))
    linarith only [this, hLcb, hc1, hwW, hw0]
  obtain ⟨lc1, lc2⟩ := abs_le.1 hLc1
  -- `y ≥ 0.97·w`
  have hY : 97 / 100 * w ≤ Real.log (1 + w) + Lc := by
    have : (1 : ℝ) / 2 ^ 21 ≤ 1 / 100 * w := by linarith only [hw0]
    linarith only [hlw1, lc1, this]
  refine ⟨by linarith only [hY, hw0], ?_⟩
  -- the error terms
  have hwP : |w * P0 + lo2| ≤ w + φ * w + 1 / 2 ^ 21 := by
    have := abs_add_le (w * P0) lo2
    have h2 := abs_sub_abs_le_abs_sub (w * P0) (Real.log (1 + w))
    rw [abs_of_nonneg (by linarith only [hlw1, hw0] : 0 ≤ Real.log (1 + w))] at h2
    linarith only [this, h2, hP, hlw2, hlo2b]
  have hφw : φ * w ≤ 1 / 2 ^ 25 * w := mul_le_mul_of_nonneg_right hφ (by linarith only [hw0])
  have hww : w * w ≤ 5 / 256 * w := mul_le_mul_of_nonneg_right hwW (by linarith only [hw0])
  have hηw : η ≤ w / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 140 ≤ 1 / 2 ^ 14 / 2 ^ 100 := by norm_num
    linarith only [hη, this, hw0]
  have hsmall : (1 : ℝ) / 2 ^ 21 ≤ w / 2 ^ 7 := by linarith only [hw0]
  have hsmall2 : (1 : ℝ) / 2 ^ 43 ≤ w / 2 ^ 29 := by linarith only [hw0]
  have hsmall3 : (1 : ℝ) / 2 ^ 44 ≤ w / 2 ^ 30 := by linarith only [hw0]
  have e : t - (Real.log (1 + w) + Lc) = (t - (w * P0 + lo2)) + (w * P0 - Real.log (1 + w)) +
      (lo2 - c * (1 - w)) - (Lc - c * (1 - w)) := by ring
  rw [e]
  have a1 := abs_add_le ((t - (w * P0 + lo2)) + (w * P0 - Real.log (1 + w)) +
    (lo2 - c * (1 - w))) (-(Lc - c * (1 - w)))
  have a2 := abs_add_le ((t - (w * P0 + lo2)) + (w * P0 - Real.log (1 + w))) (lo2 - c * (1 - w))
  have a3 := abs_add_le (t - (w * P0 + lo2)) (w * P0 - Real.log (1 + w))
  rw [abs_neg, ← sub_eq_add_neg] at a1
  have m1 := mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  have m2 := mul_le_mul_of_nonneg_left hww
    (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2 ^ 24) + 11 / 10 * (1 / 2 ^ 24))
  have m3 := mul_le_mul_of_nonneg_left hlo2b (by norm_num : (0 : ℝ) ≤ 11 / 10 * (1 / 2 ^ 24))
  have m4 : 1 / 2 ^ 24 * (φ * w) ≤ 1 / 2 ^ 24 * (1 / 2 ^ 25 * w) :=
    mul_le_mul_of_nonneg_left hφw (by norm_num)
  have m5 := mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 24))
  linarith only [a1, a2, a3, ht, hP, hlo2, hElo, hLcb, m1, m2, m3, m4, m5, hφw, hηw, hη0,
    hsmall, hsmall2, hsmall3, hw0]

end Mathri.Asinh
