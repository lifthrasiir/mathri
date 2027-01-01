/-
From the computed step to the result of the binary64 inverses: the root `T` of `step2` against a computed `t` (`step_near`), and the point `mv x T`
against `x + x (1-x) (t + (1-2x) t^2/2)` (`out_near`).
-/
module

public import Mathri.Special.BetaincInv.Step2

@[expose] public section

namespace Mathri.Special.BetaincInv

variable {x : ℝ}

/-- The point itself as a flow: `x' = x (1-x)`, `H = 1 - 2x`. -/
theorem mv_flow (h0 : 0 < x) (h1 : x < 1) (D : ℝ) :
    Flow2 (mv x) (fun t => mv x t * (1 - mv x t)) (fun t => 1 - 2 * mv x t) (1 / 2) D where
  hF := fun t _ => mv_der h0 h1 t
  hG := fun t _ => ((mv_der h0 h1 t).mul ((mv_der h0 h1 t).const_sub 1)).congr_deriv (by ring)
  g0 := fun t _ => mul_pos (mv_pos h0 h1 t) (by linarith only [mv_lt h0 h1 t])
  hH := fun t ht => by
    have := int_pow (D := D) (C := 1 / 2) 0 (fun s _ => (((mv_der h0 h1 s).const_mul 2).const_sub 1).sub_const (1 - 2 * mv x 0))
      (sub_self _) (fun s _ => by
        have p := mul_pos (mv_pos h0 h1 s) (by linarith only [mv_lt h0 h1 s] : 0 < 1 - mv x s)
        have q := sq_nonneg (1 - 2 * mv x s)
        rw [pow_zero, mul_one, abs_neg, abs_of_pos (by positivity)]
        linarith only [q]) ht
    rw [Nat.cast_zero, zero_add, zero_add, div_one, pow_one] at this
    exact this

/-- The second order in `t`, for the point. -/
theorem mv_taylor (h0 : 0 < x) (h1 : x < 1) {t : ℝ} (ht : |t| ≤ 1 / 9) :
    |mv x t - (x + x * (1 - x) * (t + (1 - 2 * x) * t ^ 2 / 2))| ≤ x * (1 - x) * (3 / 10 * |t| ^ 3) := by
  have k : |1 - 2 * mv x 0| ≤ 1 := by rw [mv_zero, abs_le]; constructor <;> linarith only [h0, h1]
  have T := taylor2 (mv_flow h0 h1 (1 / 9)) (by norm_num) (K := 1) k (by norm_num) (by norm_num) ht
  simp only [mv_zero] at T
  rw [← sub_sub]
  refine T.trans ?_
  have p := mul_pos h0 (by linarith only [h1] : 0 < 1 - x)
  rw [mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) p.le

/-- **The result.** `t` within `δ` of the root `T`. -/
theorem out_near (h0 : 0 < x) (h1 : x < 1) {t T δ : ℝ} (hT : |T| ≤ 1 / 9) (ht : |t| ≤ 1 / 9) (h : |T - t| ≤ δ) :
    |mv x T - (x + x * (1 - x) * (t + (1 - 2 * x) * t ^ 2 / 2))| ≤ x * (1 - x) * (10 / 9 * δ + 3 / 10 * |T| ^ 3) := by
  have p := mul_pos h0 (by linarith only [h1] : 0 < 1 - x)
  have a := mv_taylor h0 h1 hT
  have i : mv x T - (x + x * (1 - x) * (t + (1 - 2 * x) * t ^ 2 / 2)) =
      (mv x T - (x + x * (1 - x) * (T + (1 - 2 * x) * T ^ 2 / 2))) + x * (1 - x) * ((T - t) * (1 + (1 - 2 * x) * (T + t) / 2)) := by ring
  have c : |1 + (1 - 2 * x) * (T + t) / 2| ≤ 10 / 9 := by
    have q : |(1 - 2 * x) * (T + t)| ≤ 1 * (1 / 9 + 1 / 9) := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [h0, h1]) ((abs_add_le _ _).trans (add_le_add hT ht)) (abs_nonneg _) one_pos.le
    have q' := abs_le.1 q
    rw [abs_le]; constructor <;> linarith only [q'.1, q'.2]
  have b : |x * (1 - x) * ((T - t) * (1 + (1 - 2 * x) * (T + t) / 2))| ≤ x * (1 - x) * (δ * (10 / 9)) := by
    rw [abs_mul, abs_of_pos p, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h c (abs_nonneg _) ((abs_nonneg _).trans h)) p.le
  rw [i]
  refine (abs_add_le _ _).trans ?_
  linarith only [a, b]

/-- The step with computed quantities: `e'` for the residual over the slope, `n'` for `H(0)`. -/
theorem step_near {F G H : ℝ → ℝ} {L D K : ℝ} (W : Flow2 F G H L D) (L0 : 0 ≤ L) (hK : |H 0| ≤ K) (h8 : (K + L * D) * D ≤ 1 / 8) {e e' n' t η ν τ : ℝ}
    (he : 2 * |e| ≤ D) (hL : L * D ^ 2 ≤ 1 / 8) (h1 : |e' - e| ≤ η) (h2 : |n' - H 0| ≤ ν) (h3 : |t - (e' - n' * e' ^ 2 / 2)| ≤ τ) (he' : 2 * |e'| ≤ D) :
    ∃ T, |T| ≤ D ∧ F T = F 0 + G 0 * e ∧ |T - t| ≤ (K ^ 2 + L) * |e| ^ 3 + 17 / 16 * η + ν * e' ^ 2 / 2 + τ := by
  obtain ⟨T, t1, t2, t3⟩ := step2 W L0 hK h8 he hL
  refine ⟨T, t1, t2, ?_⟩
  have D0 : 0 ≤ D := by linarith only [he, abs_nonneg e]
  have K0 : 0 ≤ K := (abs_nonneg _).trans hK
  have η0 : 0 ≤ η := (abs_nonneg _).trans h1
  have k1 : K * D ≤ 1 / 8 := by
    have := mul_nonneg (mul_nonneg L0 D0) D0
    rw [add_mul] at h8; linarith only [h8, this]
  have i : T - t = (T - (e - H 0 * e ^ 2 / 2)) - (e' - e) * (1 - H 0 * (e + e') / 2) + (n' - H 0) * e' ^ 2 / 2 - (t - (e' - n' * e' ^ 2 / 2)) := by ring
  have c : |1 - H 0 * (e + e') / 2| ≤ 17 / 16 := by
    have q : |H 0 * (e + e')| ≤ K * D := by
      rw [abs_mul]; exact mul_le_mul hK ((abs_add_le _ _).trans (by linarith only [he, he'])) (abs_nonneg _) K0
    have q' := abs_le.1 (q.trans k1)
    rw [abs_le]; constructor <;> linarith only [q'.1, q'.2]
  have b1 : |(e' - e) * (1 - H 0 * (e + e') / 2)| ≤ η * (17 / 16) := by
    rw [abs_mul]; exact mul_le_mul h1 c (abs_nonneg _) η0
  have b2 : |(n' - H 0) * e' ^ 2 / 2| ≤ ν * e' ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg e')]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) two_pos.le
  rw [i]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) b2)) h3)
  linarith only [t3, b1]

end Mathri.Special.BetaincInv
