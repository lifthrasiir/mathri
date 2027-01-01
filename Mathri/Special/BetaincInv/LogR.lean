/-
The root against `x` from the logarithm of the target (`log_ge`, `log_le`) for `a ≤ 1`, `b x ≤ 1`; bounds of `jr` there (`jr_low`) and of the
factor from an error in `log I` over `a` to a relative error of the root (`fac_le`).
-/
module

public import Mathri.Special.BetaincInv.CmpR
public import Mathri.Special.BetaincInv.SReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathri.Special.BetaincReg.Cmp
import Mathri.Real.Log2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics Set

variable {a b x p : ℝ}

section
variable (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1)
include ha hb h0 h1

/-- `jr` against a quadratic on one side of the density, by the sign of `σ`. -/
private theorem jr_side (σ : ℝ) {c d : ℝ} (h : ∀ t ∈ Ioo 0 x, 0 ≤ σ * ((1 - t) ^ (b - 1) - (1 - c * t + d * t ^ 2))) :
    0 ≤ σ * (jr a b x - (1 - c * x * (a / (a + 1)) + d * x ^ 2 * (a / (a + 2)))) := by
  have dT : ∀ t, 0 < t → HasDerivAt (fun t => tT a b t) (a / t * tT a b t) t := fun t ht => by
    unfold tT
    refine ((Real.hasDerivAt_rpow_const (p := a) (.inl ht.ne')).div_const _).congr_deriv ?_
    rw [Real.rpow_sub_one ht.ne']; field_simp
  have dq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 - c * t * (a / (a + 1)) + d * t ^ 2 * (a / (a + 2))) (-(c * (a / (a + 1))) + d * (2 * t) * (a / (a + 2))) t := fun t => by
    refine ((((hasDerivAt_id t).const_mul c).mul_const (a / (a + 1))).const_sub 1 |>.add (((hasDerivAt_pow 2 t).const_mul d).mul_const (a / (a + 2)))).congr_deriv ?_
    norm_num
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => σ * (betainc a b t - tT a b t * (1 - c * t * (a / (a + 1)) + d * t ^ 2 * (a / (a + 2)))))
      (a * tT a b t / t * (σ * ((1 - t) ^ (b - 1) - (1 - c * t + d * t ^ 2)))) t := fun t ht => by
    have t1 : t < 1 := ht.2.trans h1
    have t0 := ht.1
    have z0 : 0 < 1 - t := by linarith only [t1]
    refine (((inc_der (b := b) ha ht.1 t1).sub ((dT t ht.1).mul (dq t))).const_mul σ).congr_deriv ?_
    rw [dn_tT ha hb, Real.rpow_sub_one z0.ne']
    field_simp
    ring
  have cont : ContinuousOn (fun t => σ * (betainc a b t - tT a b t * (1 - c * t * (a / (a + 1)) + d * t ^ 2 * (a / (a + 2))))) (Icc 0 x) := by
    refine ContinuousOn.const_mul ?_ σ |>.congr fun _ _ => rfl
    refine ContinuousOn.sub (inc_cont (b := b) ha h0.le h1) (ContinuousOn.mul ?_ (by fun_prop))
    unfold tT
    exact ContinuousOn.div_const (fun t _ => (Real.continuousAt_rpow_const t a (.inr ha.le)).continuousWithinAt) _
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) cont
    (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      have T0 := tT_pos ha hb ht.1
      have t0 := ht.1
      exact mul_nonneg (by positivity) (h t ht))
  have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
  simp only [betainc_zero, tT, Real.zero_rpow ha.ne', zero_div, zero_mul, sub_zero, mul_zero] at m
  have T0 := tT_pos ha hb h0
  refine le_of_mul_le_mul_right ?_ T0
  rw [zero_mul, mul_assoc, sub_mul, show jr a b x * tT a b x = betainc a b x from div_mul_cancel₀ _ T0.ne']
  unfold tT
  linarith only [m]

/-- `jr` from a quadratic below the density. -/
theorem jr_quad {c d : ℝ} (h : ∀ t ∈ Ioo 0 x, 1 - c * t + d * t ^ 2 ≤ (1 - t) ^ (b - 1)) :
    1 - c * x * (a / (a + 1)) + d * x ^ 2 * (a / (a + 2)) ≤ jr a b x := by
  have := jr_side ha hb h0 h1 1 (c := c) (d := d) fun t ht => by linarith only [h t ht]
  linarith only [this]

/-- `jr` from a line above it. -/
theorem jr_line {c : ℝ} (h : ∀ t ∈ Ioo 0 x, (1 - t) ^ (b - 1) ≤ 1 + c * t) : jr a b x ≤ 1 + c * x * (a / (a + 1)) := by
  have := jr_side ha hb h0 h1 (-1) (c := -c) (d := 0) fun t ht => by linarith only [h t ht]
  linarith only [this]

/-- **`jr` stays above a half**, so that `log2(1 + g)` needs no other branch. -/
theorem jr_low (a1 : a ≤ 1) (hx : x ≤ 1 / 2) (hr : x * (a + b) ≤ 1 + 1 / 2 ^ 20) : 11 / 20 ≤ jr a b x := by
  have q1 : 0 < a / (a + 1) := by positivity
  have q2 : a / (a + 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith only [ha]) (by norm_num)]; linarith only [a1]
  rcases le_or_gt b 1 with b1 | b1
  · exact (by norm_num : (11 : ℝ) / 20 ≤ 1).trans (jr_ge2 ha hb b1 h0 h1)
  rcases le_or_gt b 2 with b2 | b2
  · have := jr_quad ha hb h0 h1 (c := 1) (d := 0) fun t ht => by
      have : (1 - t) ^ (1 : ℝ) ≤ (1 - t) ^ (b - 1) := Real.rpow_le_rpow_of_exponent_ge (by linarith only [ht.2, h1]) (by linarith only [ht.1]) (by linarith only [b2])
      rw [Real.rpow_one] at this; linarith only [this]
    have m := mul_le_mul hx q2 q1.le (by norm_num)
    linarith only [this, m]
  have ax := mul_pos h0 ha
  rcases le_or_gt b 3 with b3 | b3
  · have := jr_quad ha hb h0 h1 (c := b - 1) (d := 0) fun t ht => by
      have := one_add_mul_self_le_rpow_one_add (s := -t) (p := b - 1) (by linarith only [ht.2, h1]) (by linarith only [b2])
      rw [← sub_eq_add_neg] at this
      linarith only [this]
    have c1 : (b - 1) * x ≤ 68 / 100 := by
      have := mul_le_mul_of_nonneg_right b3 h0.le
      rcases le_or_gt x (1 / 3) with c | c <;> linarith only [this, c, hr, ax]
    have m := mul_le_mul c1 q2 q1.le (by norm_num)
    linarith only [this, m]
  · obtain ⟨c, hc⟩ : ∃ c, c = b - 1 := ⟨_, rfl⟩
    have cx : c * x ≤ 1 + 1 / 2 ^ 20 := by rw [hc]; linarith only [hr, ax, h0]
    have c2 : 2 ≤ c := by linarith only [hc, b3]
    have := jr_quad ha hb h0 h1 (c := c) (d := c ^ 2 / 4) fun t ht => by
      have h := one_add_mul_self_le_rpow_one_add (s := -t) (p := c / 2) (by linarith only [ht.2, h1]) (by linarith only [c2])
      rw [← sub_eq_add_neg] at h
      have z : 0 ≤ 1 - t := by linarith only [ht.2, h1]
      have ct : c * t ≤ c * x := mul_le_mul_of_nonneg_left ht.2.le (by linarith only [c2])
      have n : 0 ≤ 1 + c / 2 * -t := by linarith only [ct, cx]
      have s := mul_le_mul h h n (Real.rpow_nonneg z _)
      rw [← Real.rpow_add_of_nonneg z (by linarith only [c2]) (by linarith only [c2]), add_halves, hc] at s
      rw [hc]; linarith only [s]
    refine le_trans ?_ this
    obtain ⟨s, hs⟩ : ∃ s, s = c * x := ⟨_, rfl⟩
    rw [← hs] at cx
    have s0 : 0 ≤ s := by rw [hs]; positivity
    rw [show c ^ 2 / 4 * x ^ 2 = s ^ 2 / 4 by rw [hs]; ring, show c * x = s from hs.symm]
    rw [show 1 - s * (a / (a + 1)) + s ^ 2 / 4 * (a / (a + 2)) = 1 - a * (s * (4 * (a + 2)) - s ^ 2 * (a + 1)) / (4 * (a + 1) * (a + 2)) by field_simp; ring]
    have k : a * (s * (4 * (a + 2)) - s ^ 2 * (a + 1)) / (4 * (a + 1) * (a + 2)) ≤ 9 / 20 := by
      rw [div_le_iff₀ (by positivity)]
      -- the bracket grows with s
      have g : s * (4 * (a + 2)) - s ^ 2 * (a + 1) ≤ (1 + 1 / 2 ^ 20) * (4 * (a + 2)) - (1 + 1 / 2 ^ 20) ^ 2 * (a + 1) := by
        have : 0 ≤ (1 + 1 / 2 ^ 20 - s) * (4 * (a + 2) - (1 + 1 / 2 ^ 20 + s) * (a + 1)) :=
          mul_nonneg (by linarith only [cx]) (by
            have := mul_le_mul_of_nonneg_right (show 1 + 1 / 2 ^ 20 + s ≤ 3 by linarith only [cx]) (by linarith only [ha] : 0 ≤ a + 1)
            linarith only [this, ha])
        linarith only [this]
      have m := mul_le_mul_of_nonneg_left g ha.le
      have a2 := mul_le_mul_of_nonneg_left a1 ha.le
      refine m.trans ?_
      linarith only [a2, a1, ha]
    linarith only [k]

/-- What remains above `x` is not small beside the slope. -/
theorem J_low (hr : b * x ≤ 1 + 1 / 2 ^ 20) : 1 / 8 * dn a b x ≤ 1 - betainc a b x := by
  have z : mv x 0 = x := by unfold mv; rw [Real.exp_zero, mul_one, sub_add_cancel, div_one]
  have D0 := dn_pos ha hb h0 h1
  have e4 : Real.exp (1 / 4) ≤ 14 / 10 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by norm_num [abs_of_pos])
    have := (abs_le.1 this).2
    norm_num at this ⊢; linarith only [this]
  have n2 : ∀ t ∈ Icc (0 : ℝ) (1 / 4), -2 ≤ nI a b x t := fun t ht => by
    have p := mv_pos h0 h1 t
    have q := mv_lt h0 h1 t
    have et := (Real.exp_le_exp.2 ht.2).trans e4
    have e1 := Real.one_le_exp ht.1
    have m : mv x t ≤ x * (14 / 10) := by
      unfold mv
      rw [div_le_iff₀ (mv_den h0 h1 t)]
      have k1 := mul_le_mul_of_nonneg_left et h0.le
      have k2 := mul_nonneg (mul_nonneg h0.le h0.le) (by linarith only [e1] : 0 ≤ Real.exp t - 1)
      linarith only [k1, k2]
    have k := mul_le_mul_of_nonneg_left m hb.le
    have k2 := mul_pos ha (by linarith only [q] : 0 < 1 - mv x t)
    unfold nI
    linarith only [k, k2, hr]
  have lo : ∀ t ∈ Icc (0 : ℝ) (1 / 4), 1 / 2 * dn a b x ≤ dn a b (mv x t) := fun t ht => by
    have M : MonotoneOn (fun t => Real.log (dn a b (mv x t)) + t * 2) (Icc 0 (1 / 4)) := by
      have D : ∀ t, HasDerivAt (fun t => Real.log (dn a b (mv x t)) + t * 2) (nI a b x t + 1 * 2) t := fun t =>
        (der_lD ha hb h0 h1 t).add ((hasDerivAt_id t).mul_const 2)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => (D t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(D t).deriv]
      rw [interior_Icc] at ht
      linarith only [n2 t ⟨ht.1.le, ht.2.le⟩]
    have m := M (left_mem_Icc.2 (by norm_num)) ht ht.1
    have D1 := dn_pos ha hb (mv_pos h0 h1 t) (mv_lt h0 h1 t)
    simp only [z, zero_mul, add_zero] at m
    have L2 : 1 / 2 ≤ Real.log 2 := by linarith only [Mathri.Real.log2_gt]
    rw [← Real.log_le_log_iff (by positivity) D1, Real.log_mul (by norm_num) D0.ne', one_div, Real.log_inv]
    linarith only [m, ht.2, L2]
  have M : MonotoneOn (fun t => betainc a b (mv x t) - t * (1 / 2 * dn a b x)) (Icc 0 (1 / 4)) := by
    have D : ∀ t, HasDerivAt (fun t => betainc a b (mv x t) - t * (1 / 2 * dn a b x)) (dn a b (mv x t) - 1 * (1 / 2 * dn a b x)) t := fun t =>
      (der_I ha h0 h1 t).sub ((hasDerivAt_id t).mul_const _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => (D t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(D t).deriv]
    rw [interior_Icc] at ht
    linarith only [lo t ⟨ht.1.le, ht.2.le⟩]
  have m := M (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  simp only [z, zero_mul, sub_zero] at m
  linarith only [m, betainc_le_one ha hb (mv_pos h0 h1 (1 / 4)).le (mv_lt h0 h1 (1 / 4)).le]

/-- **The factor** from an error of `log I` over `a`: its part `s` for the constant and `e` over `jr` for the series. -/
theorem fac_le (hx : x ≤ 1 / 2) (hr : x * (a + b) ≤ 1 + 1 / 2 ^ 20) {s e : ℝ} (s0 : 0 ≤ s) (e0 : 0 ≤ e) :
    qr a b x * (1 - x) * (s + |1 - b| * x * e / jr a b x) ≤ if b ≤ 1 then s + 1 / 2 * e else 273 / 100 * (s + e) := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have J0 : 0 < jr a b x := div_pos (betainc_pos ha hb h0 h1.le) (tT_pos ha hb h0)
  have e1 : qr a b x * (1 - x) * (s + |1 - b| * x * e / jr a b x) = (1 - x) ^ (1 - b) * (jr a b x * s + |1 - b| * x * e) := by
    rw [qr_eq ha hb h0 h1, show (1 : ℝ) - b = -b + 1 by ring, Real.rpow_add_one y0.ne']
    field_simp
  have P0 := Real.rpow_pos_of_pos y0 (1 - b)
  rw [e1]
  split_ifs with c
  · have k : (1 - x) ^ (1 - b) * jr a b x ≤ 1 := by
      have j := jr_le ha hb h0 h1 (c := (1 - x) ^ (b - 1)) fun t ht =>
        Real.rpow_le_rpow_of_nonpos y0 (by linarith only [ht.2]) (by linarith only [c])
      have := mul_le_mul_of_nonneg_left j P0.le
      rw [← Real.rpow_add y0, show 1 - b + (b - 1) = 0 by ring, Real.rpow_zero] at this
      exact this
    have k2 : (1 - x) ^ (1 - b) ≤ 1 := Real.rpow_le_one y0.le (by linarith only [h0]) (by linarith only [c])
    have k3 : |1 - b| * x ≤ 1 / 2 := by
      rw [abs_of_nonneg (by linarith only [c])]
      have := mul_le_mul (show 1 - b ≤ 1 by linarith only [hb]) hx h0.le (by norm_num)
      linarith only [this]
    have m1 := mul_le_mul_of_nonneg_right k s0
    have m2 := mul_le_mul k2 (mul_le_mul_of_nonneg_right k3 e0) (by positivity) (by norm_num)
    linarith only [m1, m2]
  · rw [not_le] at c
    have j := jr_le1 ha c.le h0 h1
    have ax := mul_pos h0 ha
    have k3 : |1 - b| * x ≤ 1 + 1 / 2 ^ 20 := by
      rw [abs_of_neg (by linarith only [c])]; linarith only [hr, ax, h0]
    have l : -Real.log (1 - x) ≤ x / (1 - x) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 y0)
      rw [Real.log_inv] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    have k2 : (1 - x) ^ (1 - b) ≤ 272 / 100 := by
      rw [Real.rpow_def_of_pos y0]
      have u : Real.log (1 - x) * (1 - b) ≤ 1 + 1 / 2 ^ 19 := by
        have m := mul_le_mul_of_nonneg_left l (by linarith only [c] : 0 ≤ b - 1)
        have : (b - 1) * (x / (1 - x)) ≤ 1 + 1 / 2 ^ 19 := by
          rw [← mul_div_assoc, div_le_iff₀ y0]; linarith only [hr, ax, hx]
        linarith only [m, this]
      refine (Real.exp_le_exp.2 u).trans ?_
      rw [Real.exp_add]
      have e2 := Real.exp_one_lt_d9
      have e3 : Real.exp (1 / 2 ^ 19) ≤ 1 + 1 / 2 ^ 18 := by
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 2 ^ 19) (by norm_num [abs_of_pos]))).2
        norm_num at this ⊢; linarith only [this]
      exact (mul_le_mul e2.le e3 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have m1 : jr a b x * s + |1 - b| * x * e ≤ (s + e) * (1 + 1 / 2 ^ 20) := by
      have q1 := mul_le_mul_of_nonneg_right j s0
      have q2 := mul_le_mul_of_nonneg_right k3 e0
      linarith only [q1, q2, s0]
    exact (mul_le_mul k2 m1 (by positivity) (by norm_num)).trans (by linarith only [s0, e0])

variable {X δ k : ℝ} (r : Root a b p X) (hx : x ≤ 3 / 4) (a1 : a ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2 ^ 13) (k1 : k ≤ 1 / 2 ^ 40)
  (hk : qr a b x * (1 - x) * δ * (1 + 1 / 2 ^ 10) ≤ k)
include r hx a1 δ0 δ1 k1 hk

/-- **The root is not far below `x`** if `log p` is not below `log I - a δ`. -/
theorem log_ge (p0 : 0 < p) (h : Real.log (betainc a b x) - a * δ ≤ Real.log p) : x * (1 - k * (1 + 1 / 2 ^ 30)) ≤ X := by
  have I0 := betainc_pos ha hb h0 h1.le
  have D0 := dn_pos ha hb h0 h1
  have ad : a * δ ≤ 1 / 2 ^ 13 := (mul_le_mul a1 δ1 δ0 (by norm_num)).trans (by norm_num)
  have ad0 : 0 ≤ a * δ := by positivity
  have q : qr a b x * dn a b x = a * betainc a b x := by unfold qr; field_simp
  refine root_ge ha hb h0 h1 r (E := betainc a b x * (a * δ)) (by positivity) (by have := mul_le_mul_of_nonneg_left ad I0.le; linarith only [this, I0]) hx k1 ?_ ?_
  · have m := mul_le_mul_of_nonneg_right hk D0.le
    have z : 0 ≤ betainc a b x * (a * δ) * (1 - x) := mul_nonneg (by positivity) (by linarith only [h1])
    rw [show qr a b x * (1 - x) * δ * (1 + 1 / 2 ^ 10) * dn a b x = (qr a b x * dn a b x) * δ * (1 - x) * (1 + 1 / 2 ^ 10) by ring, q] at m
    linarith only [m, z]
  · have e := Real.exp_le_exp.2 h
    rw [Real.exp_log p0, sub_eq_add_neg, Real.exp_add, Real.exp_log I0] at e
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a * δ))) I0.le
    linarith only [e, this]

/-- **The root is not far above `x`** if `log p` is not above `log I + a δ`. -/
theorem log_le (hr : b * x ≤ 1 + 1 / 2 ^ 20) (p0 : 0 < p) (h : Real.log p ≤ Real.log (betainc a b x) + a * δ) : X ≤ x * (1 + k * (1 + 1 / 2 ^ 30)) := by
  have I0 := betainc_pos ha hb h0 h1.le
  have D0 := dn_pos ha hb h0 h1
  have ad : a * δ ≤ 1 / 2 ^ 13 := (mul_le_mul a1 δ1 δ0 (by norm_num)).trans (by norm_num)
  have ad0 : 0 ≤ a * δ := by positivity
  have q : qr a b x * dn a b x = a * betainc a b x := by unfold qr; field_simp
  have z : 0 ≤ betainc a b x * (a * δ) * (1 - x) := mul_nonneg (by positivity) (by linarith only [h1])
  have m : betainc a b x * (a * δ) * (1 - x) * (1 + 1 / 2 ^ 10) ≤ k * dn a b x := by
    have m := mul_le_mul_of_nonneg_right hk D0.le
    rw [show qr a b x * (1 - x) * δ * (1 + 1 / 2 ^ 10) * dn a b x = (qr a b x * dn a b x) * δ * (1 - x) * (1 + 1 / 2 ^ 10) by ring, q] at m
    linarith only [m]
  have kd := mul_le_mul_of_nonneg_right k1 D0.le
  have j := J_low ha hb h0 h1 hr
  refine root_le ha hb h0 h1 r (E := betainc a b x * (a * δ) * (1 + 1 / 2 ^ 12)) (by positivity) ?_ hx k1 ?_ ?_
  · have w := mul_le_mul_of_nonneg_left (show 1 / 4 ≤ 1 - x by linarith only [hx]) (show 0 ≤ betainc a b x * (a * δ) by positivity)
    linarith only [w, m, kd, j, z, D0]
  · linarith only [m, z]
  · have e := Real.exp_le_exp.2 h
    rw [Real.exp_log p0, Real.exp_add, Real.exp_log I0] at e
    have u : Real.exp (a * δ) ≤ 1 + a * δ * (1 + 1 / 2 ^ 12) := by
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := a * δ) (by rw [abs_of_nonneg ad0]; exact ad.trans (by norm_num)))).2
      have w := mul_le_mul_of_nonneg_left ad ad0
      linarith only [this, w, ad0]
    have := mul_le_mul_of_nonneg_left u I0.le
    linarith only [e, this]

end
end Mathri.Special.BetaincInv
