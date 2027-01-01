/-
The root against a point `x`, from the value of `I` there with an error `E` (`root_ge`, `root_le`): `log I` is concave in `logit x` (`drop`), so nothing is asked
of the size of the parameters.
-/
module

public import Mathri.Special.BetaincInv.Near
import Mathri.Special.BetaincReg.Cmp
import Mathri.Special.BetaincReg.Loss
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics Set

variable {a b x p : ℝ}

section
variable (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1)
include ha hb h0 h1

private theorem n_le_m (t : ℝ) : nI a b x t ≤ dn a b (mv x t) / betainc a b (mv x t) := by
  have p := mv_pos h0 h1 t
  have q := mv_lt h0 h1 t
  have I := betainc_pos ha hb p q.le
  have D := dn_pos ha hb p q
  rcases le_or_gt (nI a b x t) 0 with c | c
  · exact c.trans (div_pos D I).le
  · have := le_inv ha hb p q c
    unfold nI at c ⊢
    rw [mul_one_div, le_div_iff₀ c] at this
    rw [le_div_iff₀ I]; linarith only [this]

private theorem der_lI (t : ℝ) : HasDerivAt (fun t => Real.log (betainc a b (mv x t))) (dn a b (mv x t) / betainc a b (mv x t)) t :=
  (der_I ha h0 h1 t).log (betainc_pos ha hb (mv_pos h0 h1 t) (mv_lt h0 h1 t).le).ne'

/-- The slope of `log I` falls. -/
theorem m_anti : Antitone fun t => dn a b (mv x t) / betainc a b (mv x t) := by
  have L : Antitone fun t => Real.log (dn a b (mv x t)) - Real.log (betainc a b (mv x t)) := by
    refine antitone_of_deriv_nonpos (fun t => ((der_lD ha hb h0 h1 t).sub (der_lI ha hb h0 h1 t)).differentiableAt) fun t => ?_
    have := ((der_lD ha hb h0 h1 t).sub (der_lI ha hb h0 h1 t)).deriv
    refine le_of_eq_of_le this ?_
    linarith only [n_le_m ha hb h0 h1 t]
  intro s t st
  have P : ∀ t, 0 < dn a b (mv x t) ∧ 0 < betainc a b (mv x t) := fun t =>
    ⟨dn_pos ha hb (mv_pos h0 h1 t) (mv_lt h0 h1 t), betainc_pos ha hb (mv_pos h0 h1 t) (mv_lt h0 h1 t).le⟩
  have := L st
  simp only at this ⊢
  rw [← Real.log_div (P t).1.ne' (P t).2.ne', ← Real.log_div (P s).1.ne' (P s).2.ne'] at this
  exact (Real.log_le_log_iff (div_pos (P t).1 (P t).2) (div_pos (P s).1 (P s).2)).1 this

/-- **Downwards `I` falls at least as fast as its slope at `x` says.** -/
theorem drop {s : ℝ} (s0 : 0 ≤ s) : betainc a b (mv x (-s)) ≤ betainc a b x * Real.exp (-(s * (dn a b x / betainc a b x))) := by
  have z : mv x 0 = x := by unfold mv; rw [Real.exp_zero, mul_one, sub_add_cancel, div_one]
  have I0 := betainc_pos ha hb h0 h1.le
  have I1 := betainc_pos ha hb (mv_pos h0 h1 (-s)) (mv_lt h0 h1 (-s)).le
  set m := dn a b x / betainc a b x with hm
  have M : MonotoneOn (fun t => Real.log (betainc a b (mv x t)) - t * m) (Iic 0) := by
    have D : ∀ t, HasDerivAt (fun t => Real.log (betainc a b (mv x t)) - t * m) (dn a b (mv x t) / betainc a b (mv x t) - 1 * m) t := fun t =>
      (der_lI ha hb h0 h1 t).sub ((hasDerivAt_id t).mul_const m)
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => (D t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(D t).deriv]
    rw [interior_Iic] at ht
    have := m_anti ha hb h0 h1 (le_of_lt ht)
    simp only [z] at this
    linarith only [this, hm]
  have := M (mem_Iic.2 (neg_nonpos.2 s0)) (mem_Iic.2 le_rfl) (neg_nonpos.2 s0)
  simp only [z, zero_mul, sub_zero] at this
  rw [← Real.log_le_log_iff I1 (mul_pos I0 (Real.exp_pos _)), Real.log_mul I0.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [this]

/-- The fall is at least `E` where the slope says so with a little room. -/
private theorem fall {E s : ℝ} (E0 : 0 ≤ E) (s0 : 0 ≤ s) (hI : E ≤ 1 / 2 ^ 12 * betainc a b x) (hk : E * (1 + 1 / 2 ^ 11) ≤ s * dn a b x) :
    betainc a b (mv x (-s)) ≤ betainc a b x - E := by
  have I0 := betainc_pos ha hb h0 h1.le
  have d := drop ha hb h0 h1 s0
  obtain ⟨y, hy⟩ : ∃ y, y = E / betainc a b x := ⟨_, rfl⟩
  have yI : y * betainc a b x = E := by rw [hy, div_mul_cancel₀ _ I0.ne']
  have y00 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 1 / 2 ^ 12 := by rw [hy, div_le_iff₀ I0]; exact hI
  have e1 : y * (1 + 2 * y) ≤ s * (dn a b x / betainc a b x) := by
    rw [mul_div_assoc', le_div_iff₀ I0, mul_right_comm, yI]
    have q := mul_le_mul_of_nonneg_left y1 E0
    linarith only [q, hk]
  have e2 : Real.exp (-(s * (dn a b x / betainc a b x))) ≤ 1 - y := by
    have h := Real.add_one_le_exp (y * (1 + 2 * y))
    refine (Real.exp_le_exp.2 (neg_le_neg e1)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith only [y1])]
    refine le_trans ?_ h
    rw [inv_le_iff_one_le_mul₀ (by linarith only [y1])]
    have q : 0 ≤ y * y * (1 - 2 * y) := mul_nonneg (mul_nonneg y00 y00) (by linarith only [y1])
    linarith only [q]
  have := mul_le_mul_of_nonneg_left e2 I0.le
  linarith only [d, this, yI]

/-- The step `s` in `logit x` for a relative step `k`. -/
private theorem step_of {E k : ℝ} (E0 : 0 ≤ E) (hx : x ≤ 3 / 4) (k1 : k ≤ 1 / 2 ^ 40) (hk : E * (1 - x) * (1 + 1 / 2 ^ 11) ≤ k * dn a b x) :
    ∃ s, 0 ≤ s ∧ s * (1 - x) = k ∧ s ≤ 1 / 2 ^ 38 ∧ E * (1 + 1 / 2 ^ 11) ≤ s * dn a b x := by
  have D0 := dn_pos ha hb h0 h1
  have y0 : 0 < 1 - x := by linarith only [h1]
  have k0 : 0 ≤ k := by
    have : 0 ≤ E * (1 - x) * (1 + 1 / 2 ^ 11) := by positivity
    exact nonneg_of_mul_nonneg_left (this.trans hk) D0
  have sk : k / (1 - x) * (1 - x) = k := div_mul_cancel₀ _ y0.ne'
  refine ⟨k / (1 - x), by positivity, sk, ?_, ?_⟩
  · rw [div_le_iff₀ y0]
    norm_num at k1 ⊢; linarith only [k1, hx]
  · refine le_of_mul_le_mul_right ?_ y0
    rw [mul_right_comm (k / (1 - x)), sk]
    linarith only [hk]

/-- **The root is not far below `x`** if `p` is not below `I - E`. -/
theorem root_ge {X E k : ℝ} (r : Root a b p X) (E0 : 0 ≤ E) (hI : E ≤ 1 / 2 ^ 12 * betainc a b x) (hx : x ≤ 3 / 4) (k1 : k ≤ 1 / 2 ^ 40)
    (hk : E * (1 - x) * (1 + 1 / 2 ^ 11) ≤ k * dn a b x) (hp : betainc a b x - E ≤ p) : x * (1 - k * (1 + 1 / 2 ^ 30)) ≤ X := by
  obtain ⟨s, s0, sk, s1, hs⟩ := step_of ha hb h0 h1 E0 hx k1 hk
  have y0 : 0 < 1 - x := by linarith only [h1]
  have k0 : 0 ≤ k := by rw [← sk]; positivity
  have e3 := (fall ha hb h0 h1 E0 s0 hI hs).trans hp
  have le : mv x (-s) ≤ X := by
    by_contra c
    exact absurd e3 (not_le.2 ((r.lt ha hb (mv_pos h0 h1 _) (mv_lt h0 h1 _)).1.1 (not_le.1 c)))
  refine le_trans ?_ le
  have m := mv_sub h0 h1 (-s)
  have x1 := Real.add_one_le_exp (-s)
  have den : 1 - s ≤ 1 - x + x * Real.exp (-s) := by
    have q1 := mul_le_mul_of_nonneg_left x1 h0.le
    have q2 := mul_nonneg s0 y0.le
    linarith only [q1, q2]
  have ds : 0 < 1 - x + x * Real.exp (-s) := mv_den h0 h1 _
  have t : -(x * (k * (1 + 1 / 2 ^ 30))) ≤ mv x (-s) - x := by
    rw [m, le_div_iff₀ ds]
    have u1 : -(x * k) ≤ x * (1 - x) * (Real.exp (-s) - 1) := by
      have := mul_le_mul_of_nonneg_left (by linarith only [x1] : -s ≤ Real.exp (-s) - 1) (mul_pos h0 y0).le
      calc -(x * k) = x * (1 - x) * -s := by rw [← sk]; ring
        _ ≤ _ := this
    have u2 : 1 ≤ (1 + 1 / 2 ^ 30) * (1 - x + x * Real.exp (-s)) := by
      have := mul_le_mul_of_nonneg_left den (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 30)
      refine le_trans ?_ this
      norm_num at s1 ⊢; linarith only [s1]
    have := mul_le_mul_of_nonneg_left u2 (mul_nonneg h0.le k0)
    linarith only [this, u1]
  linarith only [t]

/-- **The root is not far above `x`** if `p` is not above `I + E`. -/
theorem root_le {X E k : ℝ} (r : Root a b p X) (E0 : 0 ≤ E) (hJ : E ≤ 1 / 2 ^ 12 * (1 - betainc a b x)) (hx : x ≤ 3 / 4) (k1 : k ≤ 1 / 2 ^ 40)
    (hk : E * (1 - x) * (1 + 1 / 2 ^ 11) ≤ k * dn a b x) (hp : p ≤ betainc a b x + E) : X ≤ x * (1 + k * (1 + 1 / 2 ^ 30)) := by
  obtain ⟨s, s0, sk, s1, hs⟩ := step_of ha hb h0 h1 E0 hx k1 hk
  have y0 : 0 < 1 - x := by linarith only [h1]
  have y1 : 1 - x < 1 := by linarith only [h0]
  have k0 : 0 ≤ k := by rw [← sk]; positivity
  have co := betainc_add_betainc ha hb h0.le h1.le
  have ds := mv_den h0 h1 s
  have e : mv (1 - x) (-s) = 1 - mv x s := by
    have h := Real.exp_pos s
    have d2 : 0 < 1 - (1 - x) + (1 - x) * (Real.exp s)⁻¹ := by
      have : 0 < (1 - x) * (Real.exp s)⁻¹ := by positivity
      linarith only [this, h0]
    unfold mv; rw [Real.exp_neg, eq_sub_iff_add_eq, div_add_div _ _ d2.ne' ds.ne', div_eq_one_iff_eq (mul_pos d2 ds).ne']
    field_simp; ring
  have f := fall hb ha y0 y1 (x := 1 - x) E0 s0 (by rw [show betainc b a (1 - x) = 1 - betainc a b x by linarith only [co]]; exact hJ) (by rw [dn_symm]; exact hs)
  have co2 := betainc_add_betainc ha hb (mv_pos h0 h1 s).le (mv_lt h0 h1 s).le
  rw [e] at f
  have le : X ≤ mv x s := by
    by_contra c
    have := (r.lt ha hb (mv_pos h0 h1 s) (mv_lt h0 h1 s)).2.1 (not_le.1 c)
    linarith only [this, f, co, co2, hp]
  refine le.trans ?_
  have m := mv_sub h0 h1 s
  have s2 : Real.exp s - 1 ≤ s * (1 + 1 / 2 ^ 30) := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg s0]; exact s1.trans (by norm_num))
    have := (abs_le.1 h).2
    have := mul_le_mul_of_nonneg_left s1 s0
    norm_num at this ⊢; linarith only [this, ‹Real.exp s - 1 - s ≤ s ^ 2›, s0]
  have den : 1 ≤ 1 - x + x * Real.exp s := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) h0.le
    linarith only [this, mul_nonneg h0.le s0]
  have t : mv x s - x ≤ x * (k * (1 + 1 / 2 ^ 30)) := by
    rw [m, div_le_iff₀ ds]
    have u1 : x * (1 - x) * (Real.exp s - 1) ≤ x * (k * (1 + 1 / 2 ^ 30)) := by
      refine (mul_le_mul_of_nonneg_left s2 (mul_pos h0 y0).le).trans (le_of_eq ?_)
      rw [← sk]; ring
    exact u1.trans (le_mul_of_one_le_right (by positivity) den)
  linarith only [t]

end

end Mathri.Special.BetaincInv
