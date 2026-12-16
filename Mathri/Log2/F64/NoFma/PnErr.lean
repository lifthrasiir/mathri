/-
The assembly of the FMA-free binary64 `log2_pN` and `log_pN` kernels
(`Mathri.Log2.F64.P26.NoFma.Fn`, `Mathri.Log2.F64.P3.NoFma.Fn`) on real numbers, with `u = 2^-53`.

With `Y = log_b x = k·Lb + λ + log(1 + w*)/L` as in `Mathri.Log2.F64.PnErr`, both kernels end in
one rounding `y = RN(m + a)` of a sum that approximates `V = w·C0 + k·C + T + w²·Q`, which itself
approximates `Y`: `lrn_assemble` bounds `y - Y` by the errors of `m ≈ w2·q`, `a ≈ w·C0 + s`,
`s ≈ k·C + T` and `w ≈ w*`, the polynomial's, and `u·|Y|` for the last rounding.
-/
module

public import Mathri.Log2.F64.PnErr

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

/-- The cost of `w ≠ w*` in `lrn_assemble`, against `L ≥ 0.69`. -/
theorem ew_div {Ew L : ℝ} (hEw : 0 ≤ Ew) (hL : 69 / 100 ≤ L) : 255 / 254 * (Ew / L) ≤ 3 / 2 * Ew := by
  have hL0 : 0 < L := by linarith only [hL]
  have e : 255 / 254 * (Ew / L) = 255 / 254 * (Ew * L⁻¹) := by ring
  rw [e]
  have h1 : L⁻¹ ≤ 100 / 69 := by rw [inv_le_comm₀ hL0 (by norm_num)]; linarith only [hL]
  have := mul_le_mul_of_nonneg_left h1 hEw
  linarith only [this, hEw]

/-- `V = w·C0 + k·C + T + w²·Q` against `Y`. -/
theorem lrn_V {L Y k C Lb T lam ws w Q C0 φ εC ET Ew : ℝ} (hL : 69 / 100 ≤ L)
    (hY : Y = k * Lb + lam + Real.log (1 + ws) / L)
    (hw : |w - ws| ≤ Ew) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 255)
    (hT : |T - lam| ≤ ET) (hC : |k * (C - Lb)| ≤ εC)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |w * C0 + (k * C + T) + w * w * Q - Y| ≤ εC + ET + φ * |w| + 255 / 254 * (Ew / L) := by
  have hL0 : 0 < L := by linarith only [hL]
  -- `log(1 + w) - log(1 + w*)`
  have hl := log_one_add_sub hwW hwsW (by norm_num : (1 : ℝ) / 255 < 1)
  have hEw : |Real.log (1 + w) / L - Real.log (1 + ws) / L| ≤ 255 / 254 * (Ew / L) := by
    rw [← sub_div, abs_div, abs_of_pos hL0]
    have e : |w - ws| / (1 - 1 / 255) = 255 / 254 * |w - ws| := by ring
    have h1 : |Real.log (1 + w) - Real.log (1 + ws)| ≤ 255 / 254 * Ew := by
      linarith only [hl, e, hw]
    calc |Real.log (1 + w) - Real.log (1 + ws)| / L ≤ 255 / 254 * Ew / L :=
          div_le_div_of_nonneg_right h1 hL0.le
      _ = 255 / 254 * (Ew / L) := by ring
  have e : w * C0 + (k * C + T) + w * w * Q - Y = k * (C - Lb) + (T - lam) +
      (w * (C0 + w * Q) - Real.log (1 + w) / L) +
      (Real.log (1 + w) / L - Real.log (1 + ws) / L) := by rw [hY]; ring
  rw [e]
  have a2 := abs_add_le (k * (C - Lb) + (T - lam) + (w * (C0 + w * Q) - Real.log (1 + w) / L))
    (Real.log (1 + w) / L - Real.log (1 + ws) / L)
  have a3 := abs_add_le (k * (C - Lb) + (T - lam)) (w * (C0 + w * Q) - Real.log (1 + w) / L)
  have a4 := abs_add_le (k * (C - Lb)) (T - lam)
  linarith only [a2, a3, a4, hC, hT, hP, hEw]

set_option maxHeartbeats 1000000 in
/-- **The assembly**: `y` against `Y`, from the errors of each step. -/
theorem lrn_assemble {η L Y k C Lb T lam ws w s a w2 q Q C0 m y φ εC Es ET Ew Ea : ℝ}
    (hη0 : 0 ≤ η) (hL : 69 / 100 ≤ L)
    (hY : Y = k * Lb + lam + Real.log (1 + ws) / L)
    (hw : |w - ws| ≤ Ew) (hwW : |w| ≤ 1 / 255) (hwsW : |ws| ≤ 1 / 255)
    (hT : |T - lam| ≤ ET) (hs : |s - (k * C + T)| ≤ Es) (hC : |k * (C - Lb)| ≤ εC)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (ha : |a - (w * C0 + s)| ≤ Ea)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η)
    (hy : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + η)
    (hP : |w * (C0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|) :
    |y - Y| ≤ (1 + 1 / 2 ^ 53) * (εC + ET + Es + Ea + φ * |w| + 255 / 254 * (Ew / L) +
      7 / 2 ^ 53 * (w * w) + 4 * η) + 1 / 2 ^ 53 * |Y| + η := by
  have hww0 : 0 ≤ w * w := mul_self_nonneg w
  rw [abs_of_nonneg hww0] at hw2
  have hV := lrn_V hL hY hw hwW hwsW hT hC hP
  -- `m - w²·Q`
  have hqb : |q| ≤ 1 + 4 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  have hw2b : |w2| ≤ w * w + w * w / 2 ^ 53 + η := by
    have := abs_sub_abs_le_abs_sub w2 (w * w)
    rw [abs_of_nonneg hww0] at this; linarith only [this, hw2]
  have hw2q : |w2 * q| ≤ (w * w + w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul hw2b hqb (abs_nonneg _) (by positivity)
  have hE6 : |w2 * q - w * w * Q| ≤ (w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) + 4 / 2 ^ 53 * (w * w) := by
    have e : w2 * q - w * w * Q = (w2 - w * w) * q + w * w * (q - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hww0]
    have h1 : |w2 - w * w| * |q| ≤ (w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) :=
      mul_le_mul (by linarith only [hw2]) hqb (abs_nonneg _) (by positivity)
    have h2 : w * w * |q - Q| ≤ w * w * (4 / 2 ^ 53) := mul_le_mul_of_nonneg_left hq hww0
    linarith only [h1, h2]
  have hmQ : |m - w * w * Q| ≤ 7 / 2 ^ 53 * (w * w) + 4 * η := by
    have e : m - w * w * Q = (m - w2 * q) + (w2 * q - w * w * Q) := by ring
    rw [e]
    have a1 := abs_add_le (m - w2 * q) (w2 * q - w * w * Q)
    have h1 := mul_le_mul_of_nonneg_left hw2q (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [a1, hm, hE6, h1, hww0, hη0]
  -- `m + a - Y`
  have hD : |m + a - Y| ≤ εC + ET + Es + Ea + φ * |w| + 255 / 254 * (Ew / L) +
      7 / 2 ^ 53 * (w * w) + 4 * η := by
    have e : m + a - Y = (m - w * w * Q) + (a - (w * C0 + s)) + (s - (k * C + T)) +
        (w * C0 + (k * C + T) + w * w * Q - Y) := by ring
    rw [e]
    have b1 := abs_add_le ((m - w * w * Q) + (a - (w * C0 + s)) + (s - (k * C + T)))
      (w * C0 + (k * C + T) + w * w * Q - Y)
    have b2 := abs_add_le ((m - w * w * Q) + (a - (w * C0 + s))) (s - (k * C + T))
    have b3 := abs_add_le (m - w * w * Q) (a - (w * C0 + s))
    linarith only [b1, b2, b3, hmQ, ha, hs, hV]
  have hma : |m + a| ≤ |Y| + (εC + ET + Es + Ea + φ * |w| + 255 / 254 * (Ew / L) +
      7 / 2 ^ 53 * (w * w) + 4 * η) := by
    have := abs_sub_abs_le_abs_sub (m + a) Y; linarith only [this, hD]
  have h1 := mul_le_mul_of_nonneg_left hma (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have e : y - Y = (y - (m + a)) + (m + a - Y) := by ring
  rw [e]
  have := abs_add_le (y - (m + a)) (m + a - Y)
  linarith only [this, hy, hD, h1]

/-- `m = RN(w2·q)` is of the size of `w²`. -/
theorem lrn_m {η w w2 q Q m : ℝ} (hη0 : 0 ≤ η)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η) (hq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (hm : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + η) : |m| ≤ 2 * (w * w) + 3 * η := by
  have hww0 : 0 ≤ w * w := mul_self_nonneg w
  rw [abs_of_nonneg hww0] at hw2
  have hqb : |q| ≤ 1 + 4 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  have hw2b : |w2| ≤ w * w + w * w / 2 ^ 53 + η := by
    have := abs_sub_abs_le_abs_sub w2 (w * w)
    rw [abs_of_nonneg hww0] at this; linarith only [this, hw2]
  have hw2q : |w2 * q| ≤ (w * w + w * w / 2 ^ 53 + η) * (1 + 4 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul hw2b hqb (abs_nonneg _) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hw2q (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have := abs_sub_abs_le_abs_sub m (w2 * q)
  linarith only [this, hm, hw2q, h1, hww0, hη0]

end Mathri.Log2
