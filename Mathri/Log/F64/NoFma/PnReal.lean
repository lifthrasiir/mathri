/-
The assembly of the lower tiers of the binary64 logarithms without FMA (`Mathri.Log.F64.NoFma.PnKer`), on
real numbers, as `Mathri.Log.ln_sum`.
-/
module

public import Mathri.Log.F64.PnReal
public import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Log

open Mathri.Log2

set_option exponentiation.threshold 2000

/-- **The assembly** without FMA: two more roundings, in `w` and in `w·c0`, and one of `w2·q`. -/
theorem ln_sumNF {L S s w ws w2 q Q c0 a y Y φ σ η : ℝ} (hη0 : 0 ≤ η)
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hY : Y = S + Real.log (1 + ws) / L) (hs : |s - S| ≤ σ)
    (hw : |w - ws| ≤ 21 / 10 / 2 ^ 53 * |ws| + η) (hwW : |w| ≤ 1 / 1000) (hsW : |ws| ≤ 1 / 1000)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η) (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * c0 + s)| ≤ 101 / 100 / 2 ^ 53 * |w * c0| + 1 / 2 ^ 53 * |w * c0 + s| + 3 * η)
    (hy : |y - (w2 * q + a)| ≤ 101 / 100 / 2 ^ 53 * |w2 * q| + 1 / 2 ^ 53 * |w2 * q + a| + 3 * η)
    (hφ : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (c0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ 2001 / 1000 / 2 ^ 53 * |Y| + 1001 / 1000 * (σ + φ * |w|) +
      32 / 10 / 2 ^ 53 * (|ws| / L) + 30 * η := by
  have hL0 : 0 < L := by linarith only [hL1]
  have w0 := abs_nonneg w
  have ws0 := abs_nonneg ws
  have y0 := abs_nonneg Y
  have hσ : 0 ≤ σ := (abs_nonneg _).trans hs
  have hφw : 0 ≤ φ * |w| := (abs_nonneg _).trans hP
  -- `|w|` against `|ws|`, and `|ws|` against `|ws|/L`
  have hww : |w| ≤ |ws| + (21 / 10 / 2 ^ 53 * |ws| + η) := by
    have := abs_sub_abs_le_abs_sub w ws; linarith only [this, hw]
  obtain ⟨X, hX⟩ : ∃ X, X = |ws| / L := ⟨_, rfl⟩
  have hXs : |ws| = X * L := by rw [hX]; field_simp
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hsX : |ws| ≤ 24 / 10 * X := by
    rw [hXs]; have := mul_le_mul_of_nonneg_left hL2 hX0; linarith only [this]
  -- `w²`
  have hW0 : 0 ≤ w * w := mul_self_nonneg w
  have hW1 : w * w ≤ 1 / 1000 * |w| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hwW w0
  rw [abs_of_nonneg hW0] at hw2
  have hqb : |q| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  have hqb' : |q| ≤ 1 + 4 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  have e1 : |w2 * q - w * w * Q| ≤ 51 / 10 / 2 ^ 53 * (w * w) + 2 * η := by
    have := mul_close hw2 hq (le_of_eq (abs_of_nonneg hW0)) hqb'
    have h2 : (1 / 2 ^ 53 * (w * w) + η) * (1 + 4 / 2 ^ 53) + w * w * (4 / 2 ^ 53) ≤
        51 / 10 / 2 ^ 53 * (w * w) + 2 * η := by linarith only [hW0, hη0]
    exact this.trans h2
  -- the logarithm at `w` and `ws`
  have e2 : |Real.log (1 + w) / L - Real.log (1 + ws) / L| ≤ 2105 / 1000 / 2 ^ 53 * X + 2 * η := by
    have h1 := log_one_add_sub hwW hsW (by norm_num : (1 : ℝ) / 1000 < 1)
    rw [← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have h3 : (2105 / 1000 / 2 ^ 53 * X + 2 * η) * L = 2105 / 1000 / 2 ^ 53 * |ws| + 2 * η * L := by
      rw [hXs]; ring
    rw [h3]
    refine h1.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hL1 hη0
    linarith only [hw, this, ws0, hη0]
  -- `w·c0` is close to `log(1 + w)/L`
  have e8 : |w * c0| ≤ 102 / 100 * X + 5 * η := by
    have a1 := abs_add_le (w * (c0 + w * Q) - Real.log (1 + w) / L) (Real.log (1 + w) / L - w * w * Q)
    rw [show w * (c0 + w * Q) - Real.log (1 + w) / L + (Real.log (1 + w) / L - w * w * Q) = w * c0 by
      ring] at a1
    have a2 := abs_sub (Real.log (1 + w) / L) (w * w * Q)
    have a3 : |w * w * Q| ≤ w * w := by
      rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_of_le_one_right hW0 hQ
    have a4 : |Real.log (1 + w) / L| ≤ 1002 / 1000 * |w| / L := by
      rw [abs_div, abs_of_pos hL0]
      refine div_le_div_of_nonneg_right ?_ hL0.le
      have h1 := log_one_add_sub (a := w) (b := 0) (W := 1 / 1000) hwW (by simp) (by norm_num)
      rw [add_zero, Real.log_one, sub_zero, sub_zero, le_div_iff₀ (by norm_num)] at h1
      linarith only [h1, w0]
    have a5 : |w| / L ≤ 1001 / 1000 * X + 2 * η := by
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL1 hη0
      have h2 : (1001 / 1000 * X + 2 * η) * L = 1001 / 1000 * |ws| + 2 * η * L := by rw [hXs]; ring
      rw [h2]; linarith only [hww, this, ws0, hη0]
    have a6 : φ * |w| ≤ 1 / 2 ^ 20 * |w| := mul_le_mul_of_nonneg_right hφ w0
    have a7 : 1002 / 1000 * |w| / L = 1002 / 1000 * (|w| / L) := by ring
    rw [a7] at a4
    linarith only [a1, a2, a3, a4, a5, a6, hP, hW1, hww, hsX, hη0, hX0, w0]
  -- the exact value of the program's sum
  obtain ⟨V, hV⟩ : ∃ V, V = w * w * Q + (w * c0 + s) := ⟨_, rfl⟩
  have e3 : |V - Y| ≤ φ * |w| + (2105 / 1000 / 2 ^ 53 * X + 2 * η) + σ := by
    have e : V - Y = (w * (c0 + w * Q) - Real.log (1 + w) / L) +
        (Real.log (1 + w) / L - Real.log (1 + ws) / L) + (s - S) := by rw [hV, hY]; ring
    rw [e]
    have a1 := abs_add_le ((w * (c0 + w * Q) - Real.log (1 + w) / L) +
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)) (s - S)
    have a2 := abs_add_le (w * (c0 + w * Q) - Real.log (1 + w) / L)
      (Real.log (1 + w) / L - Real.log (1 + ws) / L)
    linarith only [a1, a2, hP, e2, hs]
  have bV : |V| ≤ |Y| + (φ * |w| + (2105 / 1000 / 2 ^ 53 * X + 2 * η) + σ) := by
    have := abs_sub_abs_le_abs_sub V Y; linarith only [this, e3]
  have hwQ : |w * w * Q| ≤ w * w := by
    rw [abs_mul, abs_of_nonneg hW0]; exact mul_le_of_le_one_right hW0 hQ
  have bA : |w * c0 + s| ≤ |V| + w * w := by
    have := abs_sub V (w * w * Q)
    rw [show V - w * w * Q = w * c0 + s by rw [hV]; ring] at this
    linarith only [this, hwQ]
  have e4 : w2 * q + a - V = (w2 * q - w * w * Q) + (a - (w * c0 + s)) := by rw [hV]; ring
  have e5 : |w2 * q + a - V| ≤ (51 / 10 / 2 ^ 53 * (w * w) + 2 * η) +
      (101 / 100 / 2 ^ 53 * |w * c0| + 1 / 2 ^ 53 * |w * c0 + s| + 3 * η) := by
    rw [e4]; have := abs_add_le (w2 * q - w * w * Q) (a - (w * c0 + s)); linarith only [this, e1, ha]
  have bS : |w2 * q + a| ≤ |V| + ((51 / 10 / 2 ^ 53 * (w * w) + 2 * η) +
      (101 / 100 / 2 ^ 53 * |w * c0| + 1 / 2 ^ 53 * |w * c0 + s| + 3 * η)) := by
    have := abs_sub_abs_le_abs_sub (w2 * q + a) V; linarith only [this, e5]
  have e6 := abs_add_le ((y - (w2 * q + a)) + (w2 * q + a - V)) (V - Y)
  rw [show (y - (w2 * q + a)) + (w2 * q + a - V) + (V - Y) = y - Y by ring] at e6
  have e7 := abs_add_le (y - (w2 * q + a)) (w2 * q + a - V)
  have e9 : |w2 * q| ≤ 2 * (w * w) + 2 * η := by
    have := abs_sub_abs_le_abs_sub (w2 * q) (w * w * Q); linarith only [this, e1, hwQ, hW0, hη0]
  rw [← hX]
  linarith only [e8, e9, e6, e7, hy, bS, e5, bA, bV, e3, hW1, hww, hsX, hX0, hη0, hσ, hφw, y0, hW0]

end Mathri.Log
