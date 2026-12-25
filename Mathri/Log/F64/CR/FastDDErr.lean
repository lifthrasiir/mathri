/-
The kernel `log(X + T)` of `Mathri.Log.F64.CR.FastDD` on real numbers: with `δ = T/X`,
`log(X + T) = log X + log(1 + δ)`, and `d1 = RN(d·(1 - v))`, `d = RN(δ·(1 + v))`, is within
`|δ|·v²` and a few units of `2^-106` of `log(1 + δ)` (`dd_real`).
-/
module

public import Mathri.Log.F64.CR.FastErr
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log

set_option exponentiation.threshold 2000

/-- `log(1 + δ)` within `1.001·δ²` of `δ`. -/
private theorem log_one_add_sq {δ : ℝ} (h : |δ| ≤ 1 / 2 ^ 10) :
    |Real.log (1 + δ) - δ| ≤ 1001 / 1000 * δ ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hp : 0 < 1 + δ := by linarith only [h1]
  obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds hp
  have e : 1 - 1 / (1 + δ) = δ - δ ^ 2 / (1 + δ) := by field_simp; ring
  have k : δ ^ 2 / (1 + δ) ≤ 1001 / 1000 * δ ^ 2 := by
    rw [div_le_iff₀ hp]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1001 / 1000 * (1 + δ) by linarith only [h1])
      (sq_nonneg δ)
    linarith only [this]
  have k0 : 0 ≤ δ ^ 2 / (1 + δ) := by positivity
  rw [abs_le]; constructor <;> linarith only [lo, hi, e, k, k0]

/-- `log(X + T)` on real numbers: `K = k·log 2 - log r`, `D = T·2^-k·r`. -/
theorem dd_real0 {τ v D d d1 K ℓ δ : ℝ} (hτ : τ ≤ 13 / 4) (hv : |v| ≤ 23 / 4000)
    (hδ : |δ| ≤ τ / 2 ^ 53) (hD : D = δ * (1 + v)) (hd : Rnd d D)
    (hd1 : |d1 - (-v * d + d)| ≤ 203 / 100 * |-v * d + d| / 2 ^ 53 + 1 / 2 ^ 198)
    (hℓ : ℓ = K + Real.log (1 + v) + Real.log (1 + δ)) :
    |d1| ≤ 83 / 100 / 2 ^ 51 ∧
      |K + Real.log (1 + v) + d1 - ℓ| ≤ 1 / 2 ^ 101 + τ / 2 ^ 53 * (v * v) := by
  have hδ3 : |δ| ≤ 13 / 4 / 2 ^ 53 := hδ.trans (by linarith only [hτ])
  have hlog := log_one_add_sq (hδ3.trans (by norm_num))
  have hδ2 : δ ^ 2 ≤ 11 / 2 ^ 106 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg δ) hδ3 2
    linarith only [this]
  have h1v : |1 + v| ≤ 1006 / 1000 := by
    have := abs_le.1 hv; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have bD : |D| ≤ 327 / 100 / 2 ^ 53 := by
    rw [hD, abs_mul]
    have := mul_le_mul hδ3 h1v (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ed, bd⟩ := hd.abs_le bD
  have bd' : |d| ≤ 328 / 100 / 2 ^ 53 := by linarith only [bd]
  have hvd : -v * d + d = d * (1 - v) := by ring
  have h1v' : |1 - v| ≤ 1006 / 1000 := by
    have := abs_le.1 hv; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have bm : |-v * d + d| ≤ 330 / 100 / 2 ^ 53 := by
    rw [hvd, abs_mul]
    have := mul_le_mul bd' h1v' (abs_nonneg _) (by norm_num); linarith only [this]
  have e1 : |d1 - (-v * d + d)| ≤ 203 / 100 * (330 / 100 / 2 ^ 53) / 2 ^ 53 + 1 / 2 ^ 198 := by
    linarith only [hd1, bm]
  have b1 : |d1| ≤ 331 / 100 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub d1 (-v * d + d); linarith only [this, e1, bm]
  refine ⟨by linarith only [b1], ?_⟩
  -- `d·(1 - v)` against `δ`
  have k1 : |d * (1 - v) - δ| ≤ (327 / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200) * (1006 / 1000) +
      τ / 2 ^ 53 * (v * v) := by
    have e : d * (1 - v) - δ = (d - D) * (1 - v) + -(δ * (v * v)) := by rw [hD]; ring
    rw [e]
    have h2 := abs_add_le ((d - D) * (1 - v)) (-(δ * (v * v)))
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (mul_self_nonneg v)] at h2
    have h3 := mul_le_mul ed h1v' (abs_nonneg _) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right hδ (mul_self_nonneg v)
    linarith only [h2, h3, h4]
  have e : K + Real.log (1 + v) + d1 - ℓ = (d1 - (-v * d + d)) + (d * (1 - v) - δ) +
      -(Real.log (1 + δ) - δ) := by rw [hℓ]; ring
  rw [e]
  have a2 := abs_add_le ((d1 - (-v * d + d)) + (d * (1 - v) - δ)) (-(Real.log (1 + δ) - δ))
  have a3 := abs_add_le (d1 - (-v * d + d)) (d * (1 - v) - δ)
  rw [abs_neg] at a2
  linarith only [a2, a3, e1, k1, hlog, hδ2]

/-- `dd_real0` against a `Y` near `ℓ`. -/
theorem dd_real {τ v D d d1 K Y ℓ δ : ℝ} (hτ : τ ≤ 13 / 4) (hv : |v| ≤ 23 / 4000)
    (hδ : |δ| ≤ τ / 2 ^ 53) (hD : D = δ * (1 + v)) (hd : Rnd d D) (hd1 : Rnd d1 (-v * d + d))
    (hℓ : ℓ = K + Real.log (1 + v) + Real.log (1 + δ)) (hY : |ℓ - Y| ≤ |Y| / 2 ^ 71) :
    |d1| ≤ 83 / 100 / 2 ^ 51 ∧
      |K + Real.log (1 + v) + d1 - Y| ≤ |Y| / 2 ^ 71 + 1 / 2 ^ 101 + τ / 2 ^ 53 * (v * v) := by
  obtain ⟨h1, h2⟩ := dd_real0 (d1 := d1) hτ hv hδ hD hd
    (by rw [Rnd] at hd1; linarith only [hd1, abs_nonneg (-v * d + d)]) hℓ
  have := abs_sub_le (K + Real.log (1 + v) + d1) ℓ Y
  exact ⟨h1, by linarith only [this, h2, hY]⟩

/-- `log(1 + v)` is about `v`. -/
theorem log_rest {v : ℝ} (hv : |v| ≤ 23 / 4000) :
    |Real.log (1 + v) - v| ≤ 58 / 10000 * |v| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have hp : 0 < 1 + v := by linarith only [h1]
  obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds hp
  have e : 1 - 1 / (1 + v) = v - v * v / (1 + v) := by field_simp; ring
  have k : v * v / (1 + v) ≤ 58 / 10000 * |v| := by
    rw [div_le_iff₀ hp, ← abs_mul_abs_self v]
    have h3 := mul_le_mul_of_nonneg_right hv (abs_nonneg v)
    have h4 := mul_le_mul_of_nonneg_left (show 1 - 23 / 4000 ≤ 1 + v by linarith only [h1])
      (abs_nonneg v)
    linarith only [h3, h4, abs_nonneg v]
  rw [abs_le]
  constructor <;> linarith only [lo, hi, e, k, abs_nonneg v]

end Mathri.Log
