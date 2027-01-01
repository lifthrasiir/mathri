/-
`I_x(a, b)` for `b` far below `a`: it is proportional to `b` (`raise`), unless `x` is so near 1 that it does not matter (`top_near`).
-/
module

public import Mathri.Special.BetaincReg.F64.Tiny
public import Mathri.Special.BetaincInv.Near
import Mathri.Special.BetaincReg.Loss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 FloatLib.Numerics
open Set MeasureTheory intervalIntegral
open ProbabilityTheory (beta beta_pos)

set_option exponentiation.threshold 2000

variable {a b c x M L : ℝ}

private theorem ii (ha : 0 < a) (h0 : 0 ≤ x) (h1 : x < 1) (c : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ c) volume 0 x := by
  refine (intervalIntegrable_rpow' (by linarith only [ha])).mul_continuousOn ?_
  rw [uIcc_of_le h0]
  exact ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith only [ht.2, h1])

private theorem ii1 (ha : 0 < a) (hb : 0 ≤ b) : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ b) volume 0 1 :=
  (intervalIntegrable_rpow' (by linarith only [ha])).mul_continuousOn (ContinuousOn.rpow_const (by fun_prop) fun _ _ => Or.inr hb)

private theorem ip (ha : 0 < a) : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x := intervalIntegrable_rpow' (by linarith only [ha])

private theorem pow_int (ha : 0 < a) : ∫ t in (0 : ℝ)..x, t ^ (a - 1) = x ^ a / a := by
  rw [integral_rpow (Or.inl (by linarith only [ha])), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

/-- `b B(a, b)`, 1 for a small `b`. -/
noncomputable def gB (a b : ℝ) : ℝ := b * beta a b

private theorem gB_up1 (ha : 0 < a) (hb : 0 < b) : gB a b = (a + b) * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ b := by
  have h := betainc_one ha (by linarith only [hb] : 0 < b + 1)
  unfold betainc at h
  rw [div_eq_one_iff_eq (beta_pos ha (by linarith only [hb])).ne', add_sub_cancel_right] at h
  rw [h]
  unfold gB beta
  rw [Real.Gamma_add_one hb.ne', ← add_assoc, Real.Gamma_add_one (by linarith only [ha, hb] : a + b ≠ 0)]
  have := Real.Gamma_pos_of_pos (by linarith only [ha, hb] : 0 < a + b)
  have : a + b ≠ 0 := by linarith only [ha, hb]
  field_simp

private theorem gB_hi (ha : 0 < a) (hb : 0 < b) : gB a b ≤ 1 + b / a := by
  rw [gB_up1 ha hb]
  have h : ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ b ≤ 1 / a := by
    have e : ∫ t in (0 : ℝ)..1, t ^ (a - 1) = 1 / a := by rw [pow_int ha, Real.one_rpow]
    rw [← e]
    refine integral_mono_on zero_le_one (ii1 ha hb.le) (ip ha) fun t ht => ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _) (Real.rpow_le_one (by linarith only [ht.2]) (by linarith only [ht.1]) hb.le)
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a + b)
  refine this.trans (le_of_eq ?_)
  field_simp

private theorem gB_lo (ha : 0 < a) (hb : 0 < b) {d : ℝ} (d0 : 0 < d) (d1 : d < 1) : (1 + b * Real.log d) * (1 + a * Real.log (1 - d)) ≤ gB a b ∨
    1 + b * Real.log d < 0 := by
  by_cases s : 0 ≤ 1 + b * Real.log d
  · left
    rw [gB_up1 ha hb]
    have e0 : 0 < 1 - d := by linarith only [d1]
    have h : d ^ b * ((1 - d) ^ a / a) ≤ ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ b := by
      have h1 : ∫ t in (0 : ℝ)..(1 - d), t ^ (a - 1) * (1 - t) ^ b ≤ ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ b := by
        refine integral_mono_interval le_rfl e0.le (by linarith only [d0]) ?_ (ii1 ha hb.le)
        refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
        exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith only [ht.2]) _)
      refine le_trans ?_ h1
      rw [← pow_int ha, ← intervalIntegral.integral_const_mul]
      refine integral_mono_on e0.le ((ip ha).const_mul _) (ii ha e0.le (by linarith only [d0]) _) fun t ht => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow d0.le (by linarith only [ht.2]) hb.le) (Real.rpow_nonneg ht.1 _)
    have k1 : 1 + b * Real.log d ≤ d ^ b := by
      rw [Real.rpow_def_of_pos d0]; have := Real.add_one_le_exp (Real.log d * b); linarith only [this]
    have k2 : 1 + a * Real.log (1 - d) ≤ (1 - d) ^ a := by
      rw [Real.rpow_def_of_pos e0]; have := Real.add_one_le_exp (Real.log (1 - d) * a); linarith only [this]
    have p2 : 0 ≤ (1 - d) ^ a := Real.rpow_nonneg e0.le _
    calc (1 + b * Real.log d) * (1 + a * Real.log (1 - d)) ≤ d ^ b * (1 - d) ^ a :=
          (mul_le_mul_of_nonneg_left k2 s).trans (mul_le_mul_of_nonneg_right k1 p2)
      _ = a * (d ^ b * ((1 - d) ^ a / a)) := by field_simp
      _ ≤ a * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ b := mul_le_mul_of_nonneg_left h ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hb]) ((by positivity : 0 ≤ d ^ b * ((1 - d) ^ a / a)).trans h)
  · exact .inr (not_le.1 s)

/-- The sizes for which the smaller parameter is raised. -/
structure Szs (a c b : ℝ) : Prop where
  c0 : 1 / 2 ^ 100 ≤ c
  c1 : c ≤ 1
  ca : c ≤ a
  a1 : a ≤ 2 ^ 300
  b0 : 0 < b
  b1 : b ≤ 4 * c ^ 2 / 2 ^ 120

theorem Szs.cp (h : Szs a c b) : 0 < c := lt_of_lt_of_le (by positivity) h.c0

/-- `b ≤ 2^-118 c`. -/
private theorem Szs.bc (h : Szs a c b) : b ≤ 1 / 2 ^ 118 * c := by
  have := mul_le_mul_of_nonneg_right h.c1 h.cp.le
  have h1 := h.b1
  rw [show 4 * c ^ 2 / 2 ^ 120 = 1 / 2 ^ 118 * (c * c) by ring] at h1
  linarith only [this, h1]

/-- **`b B(a, b)`** is 1. -/
theorem gB_nearC (h : Szs a c b) : |gB a b - 1| ≤ 1 / 2 ^ 107 * c := by
  have cp := h.cp
  have ha := cp.trans_le h.ca
  have bc := h.bc
  have b2 : b ≤ 1 / 2 ^ 118 := bc.trans (mul_le_of_le_one_right (by positivity) h.c1)
  have up := gB_hi ha h.b0
  have u2 : b / a ≤ 1 / 2 ^ 118 * c := by
    rw [div_le_iff₀ ha]
    have h1 := h.b1
    have h2 := mul_le_mul_of_nonneg_left h.ca (by positivity : 0 ≤ 1 / 2 ^ 118 * c)
    linarith only [h1, h2]
  have l2 := Real.log_two_lt_d9
  have ld : Real.log (1 / 2 ^ 560) = -(560 * Real.log 2) := by rw [one_div, Real.log_inv, Real.log_pow]; norm_num
  have l1 : -(2 / 2 ^ 560) ≤ Real.log (1 - 1 / 2 ^ 560) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 560)
    exact le_trans (by norm_num) this
  have e1 : -(1 / 2 ^ 108 * c) ≤ b * Real.log (1 / 2 ^ 560) := by
    rw [ld]
    have := mul_le_mul bc (by linarith only [l2] : 560 * Real.log 2 ≤ 400) (by positivity) (by positivity)
    linarith only [this, cp]
  have e2 : -(1 / 2 ^ 109 * c) ≤ a * Real.log (1 - 1 / 2 ^ 560) := by
    have h1 := mul_le_mul_of_nonneg_left l1 ha.le
    have h2 := mul_le_mul_of_nonneg_right h.a1 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 560)
    have h3 := mul_le_mul_of_nonneg_left h.c0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 109)
    have n : (2 : ℝ) ^ 300 * (2 / 2 ^ 560) ≤ 1 / 2 ^ 109 * (1 / 2 ^ 100) := by norm_num
    linarith only [h1, h2, h3, n]
  have c1 := h.c1
  have lo := (gB_lo ha h.b0 (by positivity : (0 : ℝ) < 1 / 2 ^ 560) (by norm_num)).resolve_right (by rw [not_lt]; linarith only [e1, c1])
  have p := mul_le_mul (by linarith only [e1] : 1 - 1 / 2 ^ 108 * c ≤ 1 + b * Real.log (1 / 2 ^ 560)) (by linarith only [e2] : 1 - 1 / 2 ^ 109 * c ≤ 1 + a * Real.log (1 - 1 / 2 ^ 560))
    (by linarith only [c1]) (by linarith only [e1, c1])
  have q : 1 - 1 / 2 ^ 107 * c ≤ (1 - 1 / 2 ^ 108 * c) * (1 - 1 / 2 ^ 109 * c) := by
    have := mul_pos cp cp
    linarith only [this, cp]
  rw [abs_le]; constructor <;> linarith only [p, q, lo, up, u2, cp]

theorem gB_near (h : Szs a c b) : |gB a b - 1| ≤ 1 / 2 ^ 107 := (gB_nearC h).trans (mul_le_of_le_one_right (by positivity) h.c1)

private theorem inc_gB (hb : 0 < b) : betainc a b x = b * iJ a b x / gB a b := by
  unfold betainc gB iJ
  rw [mul_div_mul_left _ _ hb.ne']

/-- `∫ t^(a-1)/(1-t)` from below, from `1 - 1/a` on for `a > 1`. -/
private theorem kern (h : Szs a c b) (h0 : 0 < x) (h1 : x < 1) (hL : 12000 / c ≤ -Real.log (1 - x)) :
    4300 / c ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (-1 : ℝ) := by
  have cp := h.cp
  have ha := cp.trans_le h.ca
  have y0 : 0 < 1 - x := by linarith only [h1]
  have c1 : 1 ≤ 1 / c := by rw [le_div_iff₀ cp, one_mul]; exact h.c1
  have lin : ∀ {s : ℝ}, 0 ≤ s → s ≤ x → ∫ t in s..x, (1 - t) ^ (-1 : ℝ) = Real.log (1 - s) - Real.log (1 - x) := fun {s} s0 s1 => by
    simp_rw [Real.rpow_neg_one]
    have := integral_comp_sub_left (a := s) (b := x) (fun u : ℝ => u⁻¹) 1
    rw [this, integral_inv_of_pos y0 (by linarith only [s1, h1]), Real.log_div (by linarith only [s1, h1]) y0.ne']
  have int0 : ∀ {s : ℝ}, 0 ≤ s → s ≤ x → IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-1 : ℝ)) volume s x := fun {s} s0 s1 => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le s1]
    exact ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith only [ht.2, h1])
  by_cases k : a ≤ 1
  · have g : ∫ t in (0 : ℝ)..x, (1 - t) ^ (-1 : ℝ) ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (-1 : ℝ) := by
      refine integral_mono_on_of_le_Ioo h0.le (int0 le_rfl h0.le) (ii ha h0.le h1 _) fun t ht => ?_
      exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [ht.2, h1]) _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (by linarith only [ht.2, h1]) (by linarith only [k]))
    rw [lin le_rfl h0.le, sub_zero, Real.log_one, zero_sub] at g
    refine le_trans ?_ (hL.trans g)
    exact div_le_div_of_nonneg_right (by norm_num) cp.le
  · have k := not_le.1 k
    have la : Real.log a ≤ 208 := by
      have := Real.log_le_log ha h.a1
      rw [Real.log_pow] at this
      have l2 := Real.log_two_lt_d9
      push_cast at this
      linarith only [this, l2]
    have i0 : 0 < 1 / a := by positivity
    have i1 : 1 / a < 1 := by rw [div_lt_one ha]; exact k
    have big : Real.log a ≤ -Real.log (1 - x) := by
      refine la.trans (le_trans ?_ hL)
      rw [show 12000 / c = 12000 * (1 / c) by ring]; linarith only [c1]
    have sx : 1 - 1 / a ≤ x := by
      have := Real.exp_le_exp.2 (by linarith only [big] : Real.log (1 - x) ≤ -Real.log a)
      rw [Real.exp_log y0, Real.exp_neg, Real.exp_log ha, ← one_div] at this
      linarith only [this]
    have s0 : 0 ≤ 1 - 1 / a := by linarith only [i1]
    have E : Real.exp (-1) ≤ (1 - 1 / a) ^ (a - 1) := by
      have q : 0 < 1 - 1 / a := by linarith only [i1]
      rw [Real.rpow_def_of_pos q, Real.exp_le_exp]
      have := Real.one_sub_inv_le_log_of_pos q
      have a1 : 0 < a - 1 := by linarith only [k]
      have m := mul_le_mul_of_nonneg_right this a1.le
      rw [show (1 - (1 - 1 / a)⁻¹) * (a - 1) = -1 by field_simp; ring] at m
      exact m
    have g1 : ∫ t in (1 - 1 / a)..x, t ^ (a - 1) * (1 - t) ^ (-1 : ℝ) ≤ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (-1 : ℝ) := by
      refine integral_mono_interval s0 sx le_rfl ?_ (ii ha h0.le h1 _)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith only [ht.2, h1]) _)
    have g2 : Real.exp (-1) * ∫ t in (1 - 1 / a)..x, (1 - t) ^ (-1 : ℝ) ≤ ∫ t in (1 - 1 / a)..x, t ^ (a - 1) * (1 - t) ^ (-1 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_mono_on sx ((int0 s0 sx).const_mul _) ((ii ha h0.le h1 _).mono_set (by
        rw [uIcc_of_le sx, uIcc_of_le h0.le]; exact Icc_subset_Icc s0 le_rfl)) fun t ht => ?_
      refine mul_le_mul_of_nonneg_right (E.trans (Real.rpow_le_rpow s0 ht.1 (by linarith only [k]))) (Real.rpow_nonneg (by linarith only [ht.2, h1]) _)
    rw [lin s0 sx, sub_sub_cancel, one_div, Real.log_inv] at g2
    refine le_trans ?_ (g2.trans (by rw [← one_div]; exact g1))
    have e := Real.exp_neg_one_gt_d9
    have t : 11790 * (1 / c) ≤ -Real.log a - Real.log (1 - x) := by
      rw [show 12000 / c = 12000 * (1 / c) by ring] at hL; linarith only [hL, la, c1]
    have := mul_le_mul e.le t (by positivity) (Real.exp_pos _).le
    rw [show 4300 / c = 4300 * (1 / c) by ring]
    linarith only [this, c1]

/-- `(1-t)^(M-1)` against `(1-t)^(b-1)`. -/
private theorem iJ_step (ha : 0 < a) (h : b ≤ M) (h0 : 0 < x) (h1 : x < 1) :
    iJ a M x ≤ iJ a b x ∧ (1 - (M - b) * -Real.log (1 - x)) * iJ a b x ≤ iJ a M x := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have sp : ∀ {t : ℝ}, t < x → (1 - t) ^ (M - 1) = (1 - t) ^ (b - 1) * (1 - t) ^ (M - b) := fun {t} ht => by
    rw [← Real.rpow_add (by linarith only [ht, h1])]; ring_nf
  constructor
  · refine integral_mono_on_of_le_Ioo h0.le (ii ha h0.le h1 _) (ii ha h0.le h1 _) fun t ht => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _)
    exact Real.rpow_le_rpow_of_exponent_ge (by linarith only [ht.2, h1]) (by linarith only [ht.1]) (by linarith only [h])
  · unfold iJ
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo h0.le ((ii ha h0.le h1 _).const_mul _) (ii ha h0.le h1 _) fun t ht => ?_
    rw [sp ht.2]
    have t0 : 0 < 1 - t := by linarith only [ht.2, h1]
    have k1 : 1 - (M - b) * -Real.log (1 - x) ≤ (1 - x) ^ (M - b) := by
      rw [Real.rpow_def_of_pos y0]; have := Real.add_one_le_exp (Real.log (1 - x) * (M - b)); linarith only [this]
    have k2 : (1 - x) ^ (M - b) ≤ (1 - t) ^ (M - b) := Real.rpow_le_rpow y0.le (by linarith only [ht.2]) (by linarith only [h])
    have := mul_le_mul_of_nonneg_left (k1.trans k2) (mul_nonneg (Real.rpow_nonneg ht.1.le (a - 1)) (Real.rpow_nonneg t0.le (b - 1)))
    linarith only [this]

/-- The logarithm of `1 - x` is bounded where `I` is. -/
theorem log_bd (h : Szs a c b) (h1 : x < 1) (hI : betainc a b x ≤ 4100 * b / c) : -Real.log (1 - x) ≤ 12000 / c := by
  by_contra k
  have k := not_le.1 k
  have cp := h.cp
  have ha := cp.trans_le h.ca
  -- at the point where it is the bound
  have q0 : 0 < 12000 / c := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - Real.exp (-(12000 / c)) := ⟨_, rfl⟩
  have e1 : Real.exp (-(12000 / c)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith only [q0])
  have ez : -Real.log (1 - z) = 12000 / c := by rw [hz, sub_sub_cancel, Real.log_exp, neg_neg]
  have z0 : 0 < z := by rw [hz]; linarith only [e1]
  have z1 : z < 1 := by rw [hz]; linarith only [Real.exp_pos (-(12000 / c))]
  have zx : z ≤ x := by
    have := Real.exp_le_exp.2 (by linarith only [k] : Real.log (1 - x) ≤ -(12000 / c))
    rw [Real.exp_log (by linarith only [h1])] at this
    rw [hz]; linarith only [this]
  have K := kern h z0 z1 ez.ge
  have m := iJ_mono (b := b) ha z0 zx h1
  have lo : (1 - b * (12000 / c)) * (4300 / c) ≤ iJ a b z := by
    have s := (iJ_step (b := 0) (M := b) ha h.b0.le z0 z1).2
    have bs : b * (12000 / c) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h.bc q0.le
      rw [show 1 / 2 ^ 118 * c * (12000 / c) = 1 / 2 ^ 118 * 12000 by field_simp] at this
      exact this.trans (by norm_num)
    rw [sub_zero, ez] at s
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [bs])) s
    unfold iJ; rw [zero_sub]; exact K
  have bs : b * (12000 / c) ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_right h.bc q0.le
    rw [show 1 / 2 ^ 118 * c * (12000 / c) = 1 / 2 ^ 118 * 12000 by field_simp] at this
    exact this.trans (by norm_num)
  have lo2 : 4200 / c ≤ iJ a b x := by
    refine le_trans ?_ (lo.trans m)
    have := mul_le_mul_of_nonneg_right (by linarith only [bs] : 99 / 100 ≤ 1 - b * (12000 / c)) (by positivity : 0 ≤ 4300 / c)
    refine le_trans ?_ this
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) cp.le
  have g := abs_le.1 (gB_near h)
  have n : (1 : ℝ) / 2 ^ 107 ≤ 1 / 100 := by norm_num
  have gp : 0 < gB a b := by linarith only [g.1, n]
  rw [inc_gB h.b0, div_le_iff₀ gp] at hI
  have h2 := mul_le_mul_of_nonneg_left lo2 h.b0.le
  have h3 := mul_le_mul_of_nonneg_left (by linarith only [g.2, n] : gB a b ≤ 101 / 100) (by have := h.b0; positivity : 0 ≤ 4100 * b / c)
  have h4 : 0 < b / c := div_pos h.b0 cp
  have e2 : b * (4200 / c) = 4200 * (b / c) := by ring
  have e3 : 4100 * b / c = 4100 * (b / c) := by ring
  rw [e2] at h2
  rw [e3] at h3 hI
  linarith only [h2, h3, hI, h4]

/-- **The smaller parameter raised**: `I` in proportion. -/
theorem raise (h : Szs a c b) (hM : Szs a c M) (bM : b ≤ M) (h0 : 0 < x) (h1 : x < 1) (hI : betainc a b x ≤ 4100 * b / c) :
    |M / b * betainc a b x - betainc a M x| ≤ 1 / 2 ^ 102 * c * betainc a M x := by
  have cp := h.cp
  have c1 := h.c1
  have ha := cp.trans_le h.ca
  have L := log_bd h h1 hI
  have L0 : 0 ≤ -Real.log (1 - x) := by have := Real.log_nonpos (by linarith only [h1] : 0 ≤ 1 - x) (by linarith only [h0]); linarith only [this]
  obtain ⟨s1, s2⟩ := iJ_step (x := x) ha bM h0 h1
  have J0 := iJ_pos (b := b) ha h0 h1
  have JM := iJ_pos (b := M) ha h0 h1
  have g1 := abs_le.1 (gB_nearC h)
  have g2 := abs_le.1 (gB_nearC hM)
  have p1 : 0 < gB a b := by linarith only [g1.1, c1]
  have p2 : 0 < gB a M := by linarith only [g2.1, c1]
  have t : (M - b) * -Real.log (1 - x) ≤ 1 / 2 ^ 104 * c := by
    have h2 := mul_le_mul (by have := hM.b1; rw [show 4 * c ^ 2 / 2 ^ 120 = 1 / 2 ^ 118 * c * c by ring] at this; linarith only [this, h.b0] : M - b ≤ 1 / 2 ^ 118 * c * c) L L0 (by positivity)
    rw [show 1 / 2 ^ 118 * c * c * (12000 / c) = 1 / 2 ^ 118 * 12000 * c by field_simp] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (by norm_num) cp.le)
  have s3 := mul_le_mul_of_nonneg_right (by linarith only [t] : 1 - 1 / 2 ^ 104 * c ≤ 1 - (M - b) * -Real.log (1 - x)) J0.le
  rw [inc_gB h.b0, inc_gB hM.b0, show M / b * (b * iJ a b x / gB a b) = M * (iJ a b x / gB a b) by have := h.b0.ne'; field_simp,
    show M * iJ a M x / gB a M = M * (iJ a M x / gB a M) by ring, ← mul_sub, abs_mul, abs_of_pos hM.b0, ← mul_assoc, mul_comm (1 / 2 ^ 102 * c) M, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM.b0.le
  generalize iJ a b x = J at *
  generalize iJ a M x = K at *
  generalize gB a b = g at *
  generalize gB a M = k at *
  rw [show J / g - K / k = (J * k - K * g) / (g * k) by field_simp, abs_div, abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2),
    show 1 / 2 ^ 102 * c * (K / k) * (g * k) = 1 / 2 ^ 102 * c * K * g by field_simp]
  have cK := mul_pos cp JM
  have cc : c * c ≤ c := mul_le_of_le_one_left cp.le c1
  have ccK := mul_le_mul_of_nonneg_right cc JM.le
  have j1 : J ≤ (1 + 2 / 2 ^ 104 * c) * K := by
    have h1 := mul_le_mul_of_nonneg_left (s3.trans s2) (by positivity : 0 ≤ 1 + 2 / 2 ^ 104 * c)
    have q : 1 ≤ (1 + 2 / 2 ^ 104 * c) * (1 - 1 / 2 ^ 104 * c) := by linarith only [cc, cp]
    have h2 := mul_le_mul_of_nonneg_right q J0.le
    linarith only [h1, h2]
  have k1 := mul_le_mul_of_nonneg_left (by linarith only [g1.1, c1] : 99 / 100 ≤ g) (by positivity : 0 ≤ 1 / 2 ^ 102 * c * K)
  have a1 := mul_le_mul j1 (by linarith only [g2.2] : k ≤ 1 + 1 / 2 ^ 107 * c) p2.le (by positivity)
  have a2 := mul_le_mul s1 (by linarith only [g2.1] : 1 - 1 / 2 ^ 107 * c ≤ k) (by linarith only [c1]) J0.le
  have a3 := mul_le_mul_of_nonneg_left (by linarith only [g1.1] : 1 - 1 / 2 ^ 107 * c ≤ g) JM.le
  have a4 := mul_le_mul_of_nonneg_left (by linarith only [g1.2] : g ≤ 1 + 1 / 2 ^ 107 * c) JM.le
  rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, k1, cK, ccK]

/-- `I` against the density. -/
private theorem dn_low (hM : Szs a c M) (h0 : 0 < x) (h1 : x < 1) (L : -Real.log (1 - x) ≤ 12000 / c) : c * betainc a M x ≤ 13000 * dn a M x := by
  have cp := hM.cp
  have ha := cp.trans_le hM.ca
  have y0 : 0 < 1 - x := by linarith only [h1]
  have L0 : 0 ≤ -Real.log (1 - x) := by have := Real.log_nonpos y0.le (by linarith only [h0]); linarith only [this]
  have X := Real.rpow_pos_of_pos h0 a
  have b := beta_pos ha hM.b0
  have i0 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-1 : ℝ)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h0.le]
    exact ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith only [ht.2, h1])
  have e : ∫ t in (0 : ℝ)..x, (1 - t) ^ (-1 : ℝ) = -Real.log (1 - x) := by
    simp_rw [Real.rpow_neg_one]
    rw [integral_comp_sub_left (a := 0) (b := x) (fun u : ℝ => u⁻¹) 1, sub_zero, integral_inv_of_pos y0 one_pos, one_div, Real.log_inv]
  have J : iJ a M x ≤ x ^ a / a + x ^ a * -Real.log (1 - x) := by
    rw [← pow_int ha, ← e, ← intervalIntegral.integral_const_mul, ← integral_add (ip ha) (i0.const_mul _)]
    refine integral_mono_on_of_le_Ioo h0.le (ii ha h0.le h1 _) ((ip ha).add (i0.const_mul _)) fun t ht => ?_
    have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
    have p := Real.rpow_pos_of_pos ht.1 (a - 1)
    have k1 : (1 - t) ^ (M - 1) ≤ (1 - t) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge t1 (by linarith only [ht.1]) (by linarith only [hM.b0])
    have k2 : t ^ a ≤ x ^ a := Real.rpow_le_rpow ht.1.le ht.2.le ha.le
    have k3 : t ^ a = t ^ (a - 1) * t := by rw [Real.rpow_sub_one ht.1.ne']; field_simp [ht.1.ne']
    refine (mul_le_mul_of_nonneg_left k1 p.le).trans ?_
    have h2 := mul_le_mul_of_nonneg_right k2 (Real.rpow_nonneg t1.le (-1))
    have h3 : t ^ (a - 1) * (1 - t) ^ (-1 : ℝ) = t ^ (a - 1) + t ^ a * (1 - t) ^ (-1 : ℝ) := by
      rw [k3, Real.rpow_neg_one]; field_simp; ring
    linarith only [h2, h3]
  have m : 99 / 100 ≤ (1 - x) ^ M := by
    have h2 := mul_le_mul hM.bc L L0 (by positivity)
    rw [show 1 / 2 ^ 118 * c * (12000 / c) = 1 / 2 ^ 118 * 12000 by field_simp] at h2
    rw [Real.rpow_def_of_pos y0]
    have h3 := Real.add_one_le_exp (Real.log (1 - x) * M)
    have n : (1 : ℝ) / 2 ^ 118 * 12000 ≤ 1 / 100 := by norm_num
    linarith only [h2, h3, n]
  have k1 : c * (x ^ a / a) ≤ x ^ a := by
    rw [mul_div_assoc', div_le_iff₀ ha, mul_comm]; exact mul_le_mul_of_nonneg_left hM.ca X.le
  have k2 : c * (x ^ a * -Real.log (1 - x)) ≤ 12000 * x ^ a := by
    have := mul_le_mul_of_nonneg_left L (by positivity : 0 ≤ c * x ^ a)
    rw [show c * x ^ a * (12000 / c) = 12000 * x ^ a by field_simp] at this
    linarith only [this]
  have k3 := mul_le_mul_of_nonneg_left J cp.le
  have k4 := mul_le_mul_of_nonneg_left m X.le
  have key : c * iJ a M x ≤ 13000 * (x ^ a * (1 - x) ^ M) := by linarith only [k1, k2, k3, k4, X]
  have := div_le_div_of_nonneg_right key b.le
  unfold dn
  rw [show c * betainc a M x = c * iJ a M x / beta a M by unfold betainc iJ; ring, mul_div_assoc']
  exact this

/-- `mv` against its start. -/
theorem mv_near (h0 : 0 < x) (h1 : x < 1) {t δ : ℝ} (ht : |t| ≤ δ) (hd : δ ≤ 1 / 4) : |mv x t - x| ≤ 2 * δ * x ∧ |mv x t - x| ≤ 2 * δ * (1 - x) := by
  have w : 0 < 1 - x := by linarith only [h1]
  have E := mv_den h0 h1 t
  have t' := abs_le.1 ht
  have d0 := (abs_nonneg t).trans ht
  have lo := Real.add_one_le_exp t
  have hi : Real.exp t ≤ 1 + t + t ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith only [ht, hd])
    linarith only [(abs_le.1 this).2]
  have sq : t ^ 2 ≤ δ * (1 / 4) := by
    rw [← sq_abs, sq]; exact mul_le_mul ht (ht.trans hd) (abs_nonneg _) d0
  have e : |Real.exp t - 1| ≤ 5 / 4 * δ := by rw [abs_le]; constructor <;> linarith only [lo, hi, sq, t'.1, t'.2, d0]
  have den : 3 / 4 ≤ 1 - x + x * Real.exp t := by
    have := mul_le_mul_of_nonneg_left (by linarith only [lo, t'.1, hd] : 3 / 4 ≤ Real.exp t) h0.le
    linarith only [this, w]
  have key : |mv x t - x| ≤ x * (1 - x) * (2 * δ) := by
    rw [mv_sub h0 h1, abs_div, abs_of_pos E, div_le_iff₀ E, abs_mul, abs_of_pos (mul_pos h0 w), mul_assoc (x * (1 - x))]
    refine mul_le_mul_of_nonneg_left (e.trans ?_) (mul_pos h0 w).le
    have := mul_le_mul_of_nonneg_left den (by linarith only [d0] : 0 ≤ 2 * δ)
    linarith only [this, d0]
  have a1 := mul_le_mul_of_nonneg_left (by linarith only [h0] : 1 - x ≤ 1) (mul_nonneg h0.le d0)
  have a2 := mul_le_mul_of_nonneg_left h1.le (mul_nonneg w.le d0)
  exact ⟨by linarith only [key, a1], by linarith only [key, a2]⟩

/-- **The root with the smaller parameter raised.** -/
theorem raise_root (h : Szs a c b) (hM : Szs a c M) (bM : b ≤ M) (h0 : 0 < x) (h1 : x < 1) (hI : betainc a b x ≤ 4100 * b / c) :
    ∃ X, Root a M (M / b * betainc a b x) X ∧ |X - x| ≤ 1 / 2 ^ 80 * x ∧ |X - x| ≤ 1 / 2 ^ 80 * (1 - x) := by
  have cp := h.cp
  have c1 := h.c1
  have ha := cp.trans_le h.ca
  have R := raise h hM bM h0 h1 hI
  have DL := dn_low hM h0 h1 (log_bd h h1 hI)
  have I0 := betainc_pos ha hM.b0 h0 h1.le
  have J0 := betainc_pos ha h.b0 h0 h1.le
  have D0 := dn_pos ha hM.b0 h0 h1
  have p0 : 0 < M / b * betainc a b x := mul_pos (div_pos hM.b0 h.b0) J0
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / 2 ^ 102 * c := ⟨_, rfl⟩
  have e0 : 0 < η := by rw [hη]; positivity
  have e1 : η ≤ 1 / 2 ^ 102 := by rw [hη]; exact mul_le_of_le_one_right (by positivity) c1
  have e2 : η ≤ 1 / 4 := e1.trans (by norm_num)
  rw [← hη] at R
  have R' := abs_le.1 R
  -- in logarithms
  have lg : |Real.log (M / b * betainc a b x) - Real.log (betainc a M x)| ≤ 2 * η := by
    rw [← Real.log_div p0.ne' I0.ne']
    have q0 := div_pos p0 I0
    have q1 : M / b * betainc a b x / betainc a M x ≤ 1 + η := by rw [div_le_iff₀ I0]; linarith only [R'.2]
    have q2 : 1 - η ≤ M / b * betainc a b x / betainc a M x := by rw [le_div_iff₀ I0]; linarith only [R'.1]
    have l1 := Real.log_le_sub_one_of_pos q0
    have l2 := Real.one_sub_inv_le_log_of_pos q0
    have l3 : (M / b * betainc a b x / betainc a M x)⁻¹ ≤ 1 + 2 * η := by
      rw [inv_eq_one_div, div_le_iff₀ q0]
      have := mul_le_mul_of_nonneg_left q2 (by linarith only [e0] : 0 ≤ 1 + 2 * η)
      have s := mul_nonneg e0.le (by linarith only [e2] : 0 ≤ 1 - 2 * η)
      linarith only [this, s]
    rw [abs_le]; constructor <;> linarith only [l1, l2, l3, q1, e0]
  obtain ⟨δ, hd⟩ : ∃ δ, δ = 2 * η / (dn a M x / betainc a M x) := ⟨_, rfl⟩
  have H0 := div_pos D0 I0
  have hδ : dn a M x / betainc a M x * δ = 2 * η := by rw [hd]; field_simp
  have d0 : 0 ≤ δ := by rw [hd]; positivity
  have d1 : δ ≤ 1 / 2 ^ 87 := by
    rw [hd, div_le_iff₀ H0, hη, mul_div_assoc', le_div_iff₀ I0]
    have := mul_le_mul_of_nonneg_left DL (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 102)
    linarith only [this, D0]
  have n : -2 ^ 20 ≤ a - (a + M) * x := by
    have h2 := mul_pos ha (by linarith only [h1] : 0 < 1 - x)
    have h3 := mul_le_mul_of_nonneg_left h1.le hM.b0.le
    have h4 := hM.bc
    linarith only [h2, h3, h4, c1]
  obtain ⟨t, ht, e⟩ := near_root ha hM.b0 h0 h1 n p0 d0 (d1.trans (by norm_num)) (by rw [hδ]; exact le_trans (by linarith only [e1]) (by norm_num : (2 : ℝ) * (1 / 2 ^ 102) ≤ 1 / 2 ^ 24)) (by rw [hδ]; exact lg)
  obtain ⟨m1, m2⟩ := mv_near h0 h1 ht (by linarith only [d1, (by norm_num : (1 : ℝ) / 2 ^ 87 ≤ 1 / 8)])
  refine ⟨mv x t, ⟨mv_pos h0 h1 t, mv_lt h0 h1 t, e⟩, m1.trans (mul_le_mul_of_nonneg_right ?_ h0.le), m2.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [h1]))⟩
  all_goals exact le_trans (by linarith only [d1]) (by norm_num : (3 : ℝ) * (1 / 2 ^ 87) ≤ 1 / 2 ^ 80)

/-- **Next to 1** for `I` not small against `b/c`. -/
theorem top_near (h : Szs a c b) (h0 : 0 < x) (h1 : x < 1) (hI : 4090 * b / c ≤ betainc a b x) : 1 - x ≤ 1 / 2 ^ 1100 := by
  have cp := h.cp
  have ha := cp.trans_le h.ca
  have up := iJ_up ha h.b0 h0 h1
  have g1 := abs_le.1 (gB_near h)
  have n : (1 : ℝ) / 2 ^ 107 ≤ 1 / 100 := by norm_num
  have p1 : 0 < gB a b := by linarith only [g1.1, n]
  have c1 : 1 ≤ 1 / c := by rw [le_div_iff₀ cp, one_mul]; exact h.c1
  have i1 : 1 / a ≤ 1 / c := one_div_le_one_div_of_le cp h.ca
  rw [inc_gB h.b0, le_div_iff₀ p1] at hI
  have h2 := mul_le_mul_of_nonneg_left (by linarith only [g1.1, n] : 99 / 100 ≤ gB a b) (by have := h.b0; positivity : 0 ≤ 4090 * b / c)
  have h3 : b * (4090 * (1 / c) * (99 / 100)) ≤ b * iJ a b x := by
    refine le_trans (le_of_eq ?_) (h2.trans hI); ring
  have h4 := le_of_mul_le_mul_left h3 h.b0
  have l : Real.log (1 - x) ≤ -(1100 * Real.log 2) := by
    have := Real.log_two_lt_d9
    linarith only [h4, up, i1, c1, this]
  have := Real.exp_le_exp.2 l
  rw [Real.exp_log (by linarith only [h1]), Real.exp_neg, show 1100 * Real.log 2 = Real.log (2 ^ 1100) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)] at this
  rwa [one_div]

end Mathri.Special.BetaincInv
