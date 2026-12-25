/-
`ψ₁(z)` between two truncations of its asymptotic series, for every `z > 0`:

    G(z) - 1/(30 z⁹) ≤ ψ₁(z) ≤ G(z),   G(z) = 1/z + 1/(2z²) + 1/(6z³) - 1/(30z⁵) + 1/(42z⁷)

by telescoping: `G(z) - G(z+1) ≥ 1/z²`, and the reverse for `G(z) - 1/(30z⁹)`, each a quotient of
polynomials with positive coefficients. And the recurrence `ψ₁(x) = 1/x² + ψ₁(x+1)`.
-/
module

public import Mathri.Special.Trigamma.Spec
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Mathri.Special.Trigamma

/-- The asymptotic series to `z^-7`. -/
noncomputable def G (z : ℝ) : ℝ :=
  1 / z + 1 / (2 * z ^ 2) + 1 / (6 * z ^ 3) - 1 / (30 * z ^ 5) + 1 / (42 * z ^ 7)

/-- The next term. -/
noncomputable def E (z : ℝ) : ℝ := 1 / (30 * z ^ 9)

private theorem G_step {z : ℝ} (hz : 0 < z) : 1 / z ^ 2 ≤ G z - G (z + 1) := by
  have h1 : 0 < z + 1 := by linarith only [hz]
  have e : G z - G (z + 1) - 1 / z ^ 2 =
      (63 * z ^ 4 + 126 * z ^ 3 + 98 * z ^ 2 + 35 * z + 5) / (210 * z ^ 7 * (z + 1) ^ 7) := by
    unfold G; field_simp; ring
  have : 0 ≤ G z - G (z + 1) - 1 / z ^ 2 := by rw [e]; positivity
  linarith only [this]

private theorem H_step {z : ℝ} (hz : 0 < z) :
    (G z - E z) - (G (z + 1) - E (z + 1)) ≤ 1 / z ^ 2 := by
  have h1 : 0 < z + 1 := by linarith only [hz]
  have e : 1 / z ^ 2 - ((G z - E z) - (G (z + 1) - E (z + 1))) =
      (175 * z ^ 6 + 525 * z ^ 5 + 709 * z ^ 4 + 543 * z ^ 3 + 247 * z ^ 2 + 63 * z + 7) /
        (210 * z ^ 9 * (z + 1) ^ 9) := by
    unfold G E; field_simp; ring
  have : 0 ≤ 1 / z ^ 2 - ((G z - E z) - (G (z + 1) - E (z + 1))) := by rw [e]; positivity
  linarith only [this]

private theorem G_pos {z : ℝ} (hz : 0 < z) : 0 < G z := by
  have e : G z = (210 * z ^ 6 + 105 * z ^ 5 + 35 * z ^ 4 - 7 * z ^ 2 + 5) / (210 * z ^ 7) := by
    unfold G; field_simp; ring
  rw [e]
  refine div_pos ?_ (by positivity)
  have h5 : 0 < z ^ 5 := by positivity
  have h6 : 0 < z ^ 6 := by positivity
  nlinarith only [h5, h6, sq_nonneg (z ^ 2 - 1 / 10)]

private theorem sum_le {z : ℝ} (hz : 0 < z) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (z + n) ^ 2 ≤ G z - G (z + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have := G_step (z := z + N) (by positivity)
    rw [show z + ((N + 1 : ℕ) : ℝ) = z + N + 1 by push_cast; ring]
    linarith only [ih, this]

private theorem le_sum {z : ℝ} (hz : 0 < z) (N : ℕ) :
    (G z - E z) - (G (z + N) - E (z + N)) ≤ ∑ n ∈ Finset.range N, 1 / (z + n) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have := H_step (z := z + N) (by positivity)
    rw [show z + ((N + 1 : ℕ) : ℝ) = z + N + 1 by push_cast; ring]
    linarith only [ih, this]

private theorem sum_le' {z : ℝ} (hz : 0 < z) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (z + n) ^ 2 ≤ G z := by
  have h1 := sum_le hz N
  have h2 := G_pos (z := z + N) (by positivity)
  linarith only [h1, h2]

private theorem summ {z : ℝ} (hz : 0 < z) : Summable fun n : ℕ => 1 / (z + n) ^ 2 :=
  summable_of_sum_range_le (fun _ => by positivity) (sum_le' hz)

theorem psi1_le {z : ℝ} (hz : 0 < z) : psi1 z ≤ G z :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) (sum_le' hz)

/-- `G(z) ≤ 2/z` from `1` on. -/
private theorem G_le {z : ℝ} (hz : 1 ≤ z) : G z - E z ≤ 2 / z := by
  have h0 : 0 < z := by linarith only [hz]
  have e : 2 / z - (G z - E z) =
      (210 * z ^ 8 - 105 * z ^ 7 - 35 * z ^ 6 + 7 * z ^ 4 - 5 * z ^ 2 + 7) / (210 * z ^ 9) := by
    unfold G E; field_simp; ring
  have h2 : 1 ≤ z ^ 2 := one_le_pow₀ hz
  have h7 : z ^ 7 ≤ z ^ 8 := pow_le_pow_right₀ hz (by norm_num)
  have h6 : z ^ 6 ≤ z ^ 8 := pow_le_pow_right₀ hz (by norm_num)
  have h4 : z ^ 2 ≤ z ^ 4 := pow_le_pow_right₀ hz (by norm_num)
  have h8 : 0 < z ^ 8 := by positivity
  have : 0 ≤ 2 / z - (G z - E z) := by
    rw [e]; exact div_nonneg (by linarith only [h2, h7, h6, h4, h8]) (by positivity)
  linarith only [this]

theorem le_psi1 {z : ℝ} (hz : 0 < z) : G z - E z ≤ psi1 z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε + 1)
  have hN1 : 1 ≤ z + N := by have : 0 < 2 / ε := by positivity
                             linarith only [this, hN, hz]
  have h1 := le_sum hz N
  have h2 := (summ hz).sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
  have h3 := G_le hN1
  have h4 : 2 / (z + N) ≤ ε := by
    rw [div_le_iff₀ (by linarith only [hN1])]
    have : 2 / ε ≤ z + N := by linarith only [hN, hz]
    rw [div_le_iff₀ hε] at this
    linarith only [this]
  unfold psi1
  linarith only [h1, h2, h3, h4]

/-- **The recurrence.** -/
theorem psi1_step {x : ℝ} (hx : 0 < x) : psi1 x = 1 / x ^ 2 + psi1 (x + 1) := by
  unfold psi1
  rw [(summ hx).tsum_eq_zero_add]
  congr 1
  · simp
  · refine tsum_congr fun n => ?_
    push_cast; ring_nf

/-- From `8` on, `G` is within `2^-28` of `ψ₁`, relative to `1/z ≤ ψ₁(z)`. -/
theorem psi1_large {z : ℝ} (hz : 8 ≤ z) :
    1 / z ≤ psi1 z ∧ psi1 z ≤ G z ∧ G z ≤ psi1 z + 1 / 2 ^ 28 * (1 / z) ∧ G z ≤ 2 := by
  have h0 : 0 < z := by linarith only [hz]
  have l := le_psi1 h0
  have hE : E z ≤ 1 / 2 ^ 28 * (1 / z) := by
    unfold E
    have h8 : (8 : ℝ) ^ 8 ≤ z ^ 8 := pow_le_pow_left₀ (by norm_num) hz 8
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : z ^ 9 = z ^ 8 * z := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h8 h0.le
    linarith only [this, h0]
  have hG := G_le (show 1 ≤ z by linarith only [hz])
  have hz1 : 1 / z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hz
  have hz2 : 2 / z = 2 * (1 / z) := by ring
  refine ⟨le_trans ?_ l, psi1_le h0, by linarith only [l, hE], by linarith only [hG, hE, hz1, hz2]⟩
  have e : G z - E z - 1 / z =
      (105 * z ^ 7 + 35 * z ^ 6 - 7 * z ^ 4 + 5 * z ^ 2 - 7) / (210 * z ^ 9) := by
    unfold G E; field_simp; ring
  have h64 : z ^ 4 ≤ z ^ 6 := pow_le_pow_right₀ (by linarith only [hz]) (by norm_num)
  have h2 : 64 ≤ z ^ 2 := by nlinarith only [hz]
  have : 0 ≤ G z - E z - 1 / z := by
    rw [e]
    refine div_nonneg ?_ (by positivity)
    have h7 : 0 < z ^ 7 := by positivity
    have h4 : 0 < z ^ 4 := by positivity
    linarith only [h64, h2, h7, h4]
  linarith only [this]

theorem psi1_pos {x : ℝ} (hx : 0 < x) : 1 / x ^ 2 < psi1 x := by
  rw [psi1_step hx]
  have : 0 < psi1 (x + 1) := by
    have h1 : 0 < x + 1 := by linarith only [hx]
    refine (summ h1).tsum_pos (fun _ => by positivity) 0 (by positivity)
  linarith only [this]

end Mathri.Special.Trigamma
