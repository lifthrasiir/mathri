/-
Real facts for the complex logarithms: the parts of `Complex.log`, its argument as `atan2`
(`arg_eq_atan2R`), and how far `log` and `atan2` move, relative to themselves, when their argument
does (`log_pert`, `log1p_pert`, `atan2R_pert`).
-/
module

public import Mathri.Real.Atan2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathri.Real.Atan
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Log

open Mathri.Real (atan2R)

/-! ## Real and imaginary part -/

/-- `Re (log (u + iv)) = log(u² + v²)/2`. -/
theorem log_re_eq (u v : ℝ) : (Complex.log ⟨u, v⟩).re = Real.log (u ^ 2 + v ^ 2) / 2 := by
  rw [Complex.log_re, Complex.norm_def, Complex.normSq_mk, Real.log_sqrt (add_nonneg (mul_self_nonneg u) (mul_self_nonneg v))]
  congr 2; ring

/-- The argument of `u + iv` is `atan2(v, u)`, off the axes. -/
theorem arg_eq_atan2R {u v : ℝ} (hu : u ≠ 0) :
    Complex.arg ⟨u, v⟩ = atan2R v u := by
  have ht : Real.tan (Complex.arg ⟨u, v⟩) = v / u := Complex.tan_arg _
  unfold atan2R
  rcases lt_or_gt_of_ne hu with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
    by_cases hv0 : 0 ≤ v
    · rw [ite_eq_left hv0, ← ht, ← Real.tan_sub_pi, Real.arctan_tan]
      · ring
      · have : ¬ Complex.arg ⟨u, v⟩ ≤ Real.pi / 2 := by
          rw [Complex.arg_le_pi_div_two_iff]
          rintro (h' | h')
          · exact absurd h (not_lt.2 h')
          · exact absurd h' (not_lt.2 hv0)
        linarith only [this]
      · have := Complex.arg_le_pi ⟨u, v⟩
        linarith only [this, Real.pi_pos]
    · rw [ite_eq_right hv0, ← ht, ← Real.tan_add_pi, Real.arctan_tan]
      · ring
      · have := Complex.neg_pi_lt_arg ⟨u, v⟩
        linarith only [this, Real.pi_pos]
      · have : ¬ -(Real.pi / 2) ≤ Complex.arg ⟨u, v⟩ := by
          rw [Complex.neg_pi_div_two_le_arg_iff]
          rintro (h' | h')
          · exact absurd h (not_lt.2 h')
          · exact absurd h' hv0
        linarith only [this]
  · rw [ite_eq_left h, ← ht, Real.arctan_tan]
    · have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h : 0 < (⟨u, v⟩ : ℂ).re ∨ _)
      exact (abs_lt.1 this).1
    · have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h : 0 < (⟨u, v⟩ : ℂ).re ∨ _)
      exact (abs_lt.1 this).2

/-! ## Perturbations -/

theorem abs_log_le {r e : ℝ} (h : |r - 1| ≤ e) (he : e ≤ 1 / 2) : |Real.log r| ≤ 2 * e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hr : 0 < r := by linarith only [h1, he]
  have a := Real.log_le_sub_one_of_pos hr
  have b := Real.one_sub_inv_le_log_of_pos hr
  have c : -(2 * e) ≤ 1 - r⁻¹ := by
    have : r⁻¹ ≤ 1 + 2 * e := by
      rw [inv_le_iff_one_le_mul₀ hr]
      nlinarith only [h1, he, h2, abs_nonneg (r - 1), h]
    linarith only [this]
  rw [abs_le]; constructor
  · linarith only [b, c]
  · have := (abs_nonneg _).trans h; linarith only [a, h2, this]

/-- Below `1/2`, `log` moves by at most `4 e` of itself when its argument moves by `e` of itself. -/
theorem log_pert {w w' e : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (he : e ≤ 1 / 2)
    (h : |w' - w| ≤ e * w) :
    0 < w' ∧ |Real.log w' - Real.log w| ≤ 4 * e * |Real.log w| := by
  have e0 : 0 ≤ e := by
    have := (abs_nonneg _).trans h
    by_contra hc; have := mul_neg_of_neg_of_pos (not_le.1 hc) hw; linarith
  have hw' : 0 < w' := by
    have := (abs_le.1 h).1
    have h2 := mul_le_mul_of_nonneg_right he hw.le
    linarith only [this, h2, hw]
  refine ⟨hw', ?_⟩
  rw [← Real.log_div hw'.ne' hw.ne']
  have hr : |w' / w - 1| ≤ e := by
    rw [div_sub_one hw.ne', abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact h
  have hl := abs_log_le hr he
  have : 1 / 2 ≤ |Real.log w| := by
    have h1 : Real.log w ≤ Real.log (1 / 2) := Real.log_le_log hw hw2
    rw [one_div, Real.log_inv] at h1
    have := Real.log_two_gt_d9
    have h3 := neg_le_abs (Real.log w)
    linarith only [h1, h3, this]
  have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 4 * e)
  linarith only [hl, this]

/-- `|T|/(1 + |T|) ≤ |log(1 + T)|`. -/
theorem le_abs_log1p {T : ℝ} (hT : -1 < T) : |T| / (1 + |T|) ≤ |Real.log (1 + T)| := by
  have hp : 0 < 1 + T := by linarith only [hT]
  rcases le_total 0 T with h | h
  · rw [abs_of_nonneg h]
    have := Real.one_sub_inv_le_log_of_pos hp
    refine le_trans (le_of_eq ?_) (this.trans (le_abs_self _))
    field_simp; ring
  · rw [abs_of_nonpos h]
    have := Real.log_le_sub_one_of_pos hp
    have h2 := neg_le_abs (Real.log (1 + T))
    refine (div_le_self (by linarith only [h]) (by linarith only [h])).trans ?_
    linarith only [this, h2]

/-- `|log(1 + T') - log(1 + T)|` is at most `|T' - T|/(1 - r)` for `T`, `T'` from `-r` up. -/
theorem log1p_lip {T T' r : ℝ} (hr : r < 1) (h : -r ≤ T) (h' : -r ≤ T') :
    |Real.log (1 + T') - Real.log (1 + T)| ≤ |T' - T| / (1 - r) := by
  have key : ∀ {a b : ℝ}, -r ≤ a → -r ≤ b →
      Real.log (1 + a) - Real.log (1 + b) ≤ |a - b| / (1 - r) := by
    intro a b ha hb
    have hp : 0 < 1 - r := by linarith only [hr]
    have pa : 0 < 1 + a := by linarith only [hp, ha]
    have pb : 0 < 1 + b := by linarith only [hp, hb]
    rw [← Real.log_div pa.ne' pb.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos pa pb)).trans ?_
    rw [div_sub_one pb.ne', show 1 + a - (1 + b) = a - b by ring]
    refine (div_le_div_of_nonneg_right (le_abs_self _) pb.le).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp (by linarith only [hb])
  rw [abs_le]
  constructor
  · have := key h h'
    rw [abs_sub_comm] at this
    linarith only [this]
  · exact key h' h

/-- For `T ≥ -17/32`, `log(1 + T)` moves by at most `8 e` of itself when `T` moves by `e` of
itself. -/
theorem log1p_pert {T T' e : ℝ} (hT : -17 / 32 ≤ T) (he0 : 0 ≤ e) (he : e ≤ 1 / 8)
    (h : |T' - T| ≤ e * |T|) :
    -1 < T' ∧ |Real.log (1 + T') - Real.log (1 + T)| ≤ 8 * e * |Real.log (1 + T)| := by
  have hp : 0 < 1 + T := by linarith only [hT]
  have hb := le_abs_log1p (T := T) (by linarith only [hT])
  have hT0 := abs_nonneg T
  -- the ratio
  have hq : |T| / (1 + T) ≤ 4 * (|T| / (1 + |T|)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp (by linarith only [hT0])]
    rcases le_total 0 T with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith only [h0]
    · rw [abs_of_nonpos h0]; nlinarith only [h0, hT]
  have hr : |(1 + T') / (1 + T) - 1| ≤ e * (4 * (|T| / (1 + |T|))) := by
    rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, show 1 + T' - (1 + T) = T' - T by ring]
    refine le_trans (div_le_div_of_nonneg_right h hp.le) ?_
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hq he0
  have h1 : |T| / (1 + |T|) ≤ 1 := by
    rw [div_le_one (by linarith only [hT0])]; linarith only
  have hle : e * (4 * (|T| / (1 + |T|))) ≤ 1 / 2 := by nlinarith only [he0, he, h1]
  have hT' : 0 < 1 + T' := by
    have a := (abs_le.1 (hr.trans hle)).1
    have : 0 < (1 + T') / (1 + T) := by linarith only [a]
    exact (div_pos_iff_of_pos_right hp).1 this
  refine ⟨by linarith only [hT'], ?_⟩
  rw [← Real.log_div hT'.ne' hp.ne']
  refine (abs_log_le hr hle).trans ?_
  have := mul_le_mul_of_nonneg_left hb (by linarith only [he0] : 0 ≤ 8 * e)
  linarith only [this]

private theorem arctan_pert {Q Q' e : ℝ} (hQ : 0 < Q) (he0 : 0 ≤ e) (he : e ≤ 1 / 2)
    (h : |Q' - Q| ≤ e * Q) : |Real.arctan Q' - Real.arctan Q| ≤ 2 * e * Real.arctan Q := by
  have hQ' : Q / 2 ≤ Q' := by
    have := (abs_le.1 h).1; nlinarith only [this, he, hQ]
  have hQQ : Q ^ 2 / 2 ≤ Q' * Q := by nlinarith only [hQ', hQ]
  have hs := sq_nonneg Q
  refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hQQ, hs])).trans ?_
  have hd : (1 + Q ^ 2) / 2 ≤ 1 + Q' * Q := by linarith only [hQQ]
  calc |Q' - Q| / (1 + Q' * Q) ≤ e * Q / ((1 + Q ^ 2) / 2) :=
        div_le_div₀ (by positivity) h (by positivity) hd
    _ = 2 * e * (Q / (1 + Q ^ 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Mathri.Real.div_one_add_sq_le_arctan hQ.le) (by linarith only [he0])

/-- `atan2(y, u)` moves by at most `3 e` of itself when `u` moves by `e` of itself. -/
theorem atan2R_pert3 {y u u' e : ℝ} (hy : y ≠ 0) (hu : u ≠ 0) (he0 : 0 ≤ e) (he : e ≤ 1 / 4)
    (h : |u' - u| ≤ e * |u|) :
    u' ≠ 0 ∧ |atan2R y u' - atan2R y u| ≤ 3 * e * |atan2R y u| := by
  have hua := abs_pos.2 hu
  have hya := abs_pos.2 hy
  -- the sign and the magnitude of `u'`
  have hs : (0 < u' ↔ 0 < u) ∧ u' ≠ 0 := by
    have hk := mul_le_mul_of_nonneg_right he hua.le
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases lt_or_gt_of_ne hu with h0 | h0
    · rw [abs_of_neg h0] at hk h2
      have : u' < 0 := by linarith only [hk, h2, h0]
      exact ⟨⟨fun a => absurd a (by linarith only [this]), fun a => absurd a (by linarith only [h0])⟩, this.ne⟩
    · rw [abs_of_pos h0] at hk h1
      have : 0 < u' := by linarith only [hk, h1, h0]
      exact ⟨⟨fun _ => h0, fun _ => this⟩, this.ne'⟩
  have hu' := abs_pos.2 hs.2
  have hm : |(|u'| - |u|)| ≤ e * |u| := (abs_abs_sub_abs_le _ _).trans h
  refine ⟨hs.2, ?_⟩
  rw [Mathri.Real.atan2R_abs hy hs.2, Mathri.Real.atan2R_abs hy hu]
  simp only [hs.1]
  have hQ : 0 < |y| / |u| := div_pos hya hua
  have hlow : 3 / 4 * |u| ≤ |u'| := by
    have := (abs_le.1 hm).1; nlinarith only [this, he, hua]
  have hd : |(|y| / |u'| - |y| / |u|)| ≤ 4 / 3 * e * (|y| / |u|) := by
    have e1 : |y| / |u'| - |y| / |u| = -(|u'| - |u|) / |u'| * (|y| / |u|) := by
      field_simp; ring
    rw [e1, abs_mul, abs_of_pos hQ, abs_div, abs_neg, abs_of_pos hu']
    refine mul_le_mul_of_nonneg_right ?_ hQ.le
    rw [div_le_iff₀ hu']
    nlinarith only [hm, hlow, he0]
  have ha := arctan_pert hQ (by linarith only [he0] : 0 ≤ 4 / 3 * e) (by linarith only [he]) hd
  have hat : 0 < Real.arctan (|y| / |u|) := Real.arctan_pos.2 hQ
  have hat2 := Real.arctan_lt_pi_div_two (|y| / |u|)
  have hfin : |(if 0 < u then Real.arctan (|y| / |u'|) else Real.pi - Real.arctan (|y| / |u'|)) -
      (if 0 < u then Real.arctan (|y| / |u|) else Real.pi - Real.arctan (|y| / |u|))| ≤
      3 * e * |if 0 < u then Real.arctan (|y| / |u|) else Real.pi - Real.arctan (|y| / |u|)| := by
    split_ifs
    · rw [abs_of_pos hat]
      have := mul_nonneg he0 hat.le; linarith only [ha, this]
    · rw [abs_of_pos (by linarith only [hat2, Real.pi_pos, hat] :
        0 < Real.pi - Real.arctan (|y| / |u|)),
        show ∀ a b : ℝ, Real.pi - a - (Real.pi - b) = -(a - b) by intros; ring, abs_neg]
      have h1 : Real.arctan (|y| / |u|) ≤ Real.pi - Real.arctan (|y| / |u|) := by
        linarith only [hat2]
      have := mul_le_mul_of_nonneg_left h1 he0
      have h2 := mul_nonneg he0 hat.le
      linarith only [ha, this, h2]
  rw [← mul_sub, abs_mul, abs_mul]
  have hsg : |(if 0 < y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  rw [hsg, one_mul, one_mul]; exact hfin

theorem atan2R_pert {y u u' e : ℝ} (hy : y ≠ 0) (hu : u ≠ 0) (he0 : 0 ≤ e) (he : e ≤ 1 / 4)
    (h : |u' - u| ≤ e * |u|) :
    u' ≠ 0 ∧ |atan2R y u' - atan2R y u| ≤ 4 * e * |atan2R y u| := by
  obtain ⟨h1, h2⟩ := atan2R_pert3 hy hu he0 he h
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (by linarith only [he0]) (abs_nonneg _))⟩

/-- `|atan2(y, u)|` is at least `m/2` for `m ≤ 1`, `m ≤ |y|/|u|`. -/
theorem atan2R_lower {y u m : ℝ} (hy : y ≠ 0) (hu : u ≠ 0) (hm0 : 0 < m) (hm : m ≤ 1)
    (h : m * |u| ≤ |y|) : m / 2 ≤ |atan2R y u| := by
  have hQ : m ≤ |y| / |u| := (le_div_iff₀ (abs_pos.2 hu)).2 h
  have h1 : m / 2 ≤ Real.arctan (|y| / |u|) := by
    refine le_trans ?_ (Real.arctan_strictMono.monotone hQ)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hm0.le)
    exact div_le_div_of_nonneg_left hm0.le (by positivity) (by nlinarith only [hm, hm0])
  have h2 := Real.arctan_lt_pi_div_two (|y| / |u|)
  rw [Mathri.Real.atan2R_abs hy hu, abs_mul]
  have hsg : |(if 0 < y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  rw [hsg, one_mul]
  split_ifs
  · exact h1.trans (le_abs_self _)
  · refine le_trans ?_ (le_abs_self _)
    linarith only [h1, h2, Real.pi_gt_three, hm]

end Mathri.Complex.Log
