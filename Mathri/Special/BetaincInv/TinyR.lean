/-
The root for two small parameters: `log(x/(1-x)) = (a v - b w)/(a b)` but for a term of the order of `(a+b) log(x)^2` (`logit_near`), by the two
integrals of `inc_iJ`, each of which is `1/a + log(x/(1-x))`.
-/
module

public import Mathri.Special.BetaincReg.F64.Tiny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Real FloatLib.Numerics Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64
open Set MeasureTheory intervalIntegral

variable {a b x : ℝ}

private theorem ii (ha : 0 < a) (h0 : 0 ≤ x) (h1 : x < 1) (c : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ c) volume 0 x := by
  refine (intervalIntegrable_rpow' (by linarith only [ha])).mul_continuousOn ?_
  rw [uIcc_of_le h0]
  exact ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith only [ht.2, h1])

private theorem ip (ha : 0 < a) : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x := intervalIntegrable_rpow' (by linarith only [ha])

private theorem pow_int (ha : 0 < a) : ∫ t in (0 : ℝ)..x, t ^ (a - 1) = x ^ a / a := by
  rw [integral_rpow (Or.inl (by linarith only [ha])), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

private theorem cinv (_h0 : 0 ≤ x) (h1 : x < 1) : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (uIcc 0 x) := by
  rw [uIcc_of_le _h0]
  exact ContinuousOn.inv₀ (by fun_prop) fun t ht => by linarith only [ht.2, h1]

private theorem linv (_h0 : 0 < x) (h1 : x < 1) : ∫ t in (0 : ℝ)..x, (1 - t)⁻¹ = -Real.log (1 - x) := by
  have := integral_comp_sub_left (a := 0) (b := x) (fun u : ℝ => u⁻¹) 1
  rw [this, sub_zero, integral_inv_of_pos (by linarith only [h1]) one_pos, one_div, Real.log_inv]

/-- `x^a/a = 1/a + log x`, nearly. -/
private theorem pw_near (ha : 0 < a) (h0 : 0 < x) (h1 : x < 1) (h : a * -Real.log x ≤ 1) :
    1 / a + Real.log x ≤ x ^ a / a ∧ x ^ a / a ≤ 1 / a + Real.log x + a * Real.log x ^ 2 := by
  have l0 : Real.log x ≤ 0 := Real.log_nonpos h0.le h1.le
  have e : x ^ a = Real.exp (Real.log x * a) := Real.rpow_def_of_pos h0 a
  have q := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := Real.log x * a) (abs_le.2 ⟨by linarith only [h], by
    have := mul_nonpos_of_nonpos_of_nonneg l0 ha.le; linarith only [this]⟩))).2
  have q' := Real.add_one_le_exp (Real.log x * a)
  constructor
  · rw [le_div_iff₀ ha, add_mul, one_div, inv_mul_cancel₀ ha.ne', e]; linarith only [q']
  · rw [div_le_iff₀ ha, e, show (1 / a + Real.log x + a * Real.log x ^ 2) * a = 1 + Real.log x * a + (Real.log x * a) ^ 2 by field_simp]
    linarith only [q]

/-- **The integral** `∫ t^(a-1) (1-t)^(b-1)` is `1/a + log(x/(1-x))`, nearly. -/
theorem iJ_logit (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (h : a * -Real.log x ≤ 1) :
    |iJ a b x - (1 / a + (Real.log x - Real.log (1 - x)))| ≤ a * (Real.log x ^ 2 + 4) + b * (2 * (1 - Real.log (1 - x)) * -Real.log (1 - x)) := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have L0 : 0 ≤ -Real.log (1 - x) := by have := Real.log_nonpos y0.le (by linarith only [h0]); linarith only [this]
  obtain ⟨p1, p2⟩ := pw_near ha h0 h1 h
  have iv : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) volume 0 x := (cinv h0.le h1).intervalIntegrable
  have F : ∀ {f : ℝ → ℝ}, iJ a b x = ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) := fun {_} => rfl
  generalize eL : -Real.log (1 - x) = L at *
  have eL' : Real.log (1 - x) = -L := by rw [← eL, neg_neg]
  rw [eL']
  have up : iJ a b x ≤ x ^ a / a + L := by
    rw [F (f := id), ← pow_int ha, ← eL, ← linv h0 h1, ← integral_add (ip ha) iv]
    refine integral_mono_on_of_le_Ioo h0.le (ii ha h0.le h1 _) ((ip ha).add iv) fun t ht => ?_
    have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
    have k1 : (1 - t) ^ (b - 1) ≤ (1 - t)⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge t1 (by linarith only [ht.1]) (by linarith only [hb])
    have k2 : t ^ a ≤ 1 := Real.rpow_le_one ht.1.le (by linarith only [t1]) ha.le
    have k3 : t ^ (a - 1) * t = t ^ a := by rw [← Real.rpow_add_one ht.1.ne']; ring_nf
    have k4 := mul_le_mul_of_nonneg_left k1 (Real.rpow_nonneg ht.1.le (a - 1))
    refine k4.trans ?_
    rw [show t ^ (a - 1) * (1 - t)⁻¹ = t ^ (a - 1) + t ^ (a - 1) * t * (1 - t)⁻¹ by field_simp; ring, k3]
    have := mul_le_mul_of_nonneg_right k2 (inv_pos.2 t1).le
    linarith only [this]
  have lo : x ^ a / a + L - (4 * a + b * (2 * (1 + L) * L)) ≤ iJ a b x := by
    have i2 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 x := intervalIntegrable_rpow' (by norm_num)
    have e2 : ∫ t in (0 : ℝ)..x, t ^ (-(1 / 2) : ℝ) = 2 * √x := by
      rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow, show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num)]; ring
    have sx : √x ≤ 1 := Real.sqrt_le_one.2 h1.le
    have E : x ^ a / a + (1 - b * (2 * (1 + L))) * L - 2 * a * (2 * √x) =
        ∫ t in (0 : ℝ)..x, (t ^ (a - 1) + (1 - b * (2 * (1 + L))) * (1 - t)⁻¹ - 2 * a * t ^ (-(1 / 2) : ℝ)) := by
      rw [integral_sub ((ip ha).add (iv.const_mul _)) (i2.const_mul _), integral_add (ip ha) (iv.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, pow_int ha, linv h0 h1, eL, e2]
    have M : x ^ a / a + (1 - b * (2 * (1 + L))) * L - 2 * a * (2 * √x) ≤ iJ a b x := by
      rw [E, F (f := id)]
      refine integral_mono_on_of_le_Ioo h0.le (((ip ha).add (iv.const_mul _)).sub (i2.const_mul _)) (ii ha h0.le h1 _) fun t ht => ?_
      have t0 := ht.1
      have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
      have r0 := Real.sqrt_pos.2 t0
      have r1 : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith only [t1])
      have rr := Real.mul_self_sqrt t0.le
      -- `t^a` from below
      have k3 : t ^ (a - 1) * t = t ^ a := by rw [← Real.rpow_add_one t0.ne']; ring_nf
      have ka : 1 - 2 * a * (1 - t) * (√t)⁻¹ ≤ t ^ a := by
        have q := Real.add_one_le_exp (Real.log t * a)
        rw [← Real.rpow_def_of_pos t0] at q
        have l := Real.log_le_sub_one_of_pos (inv_pos.2 r0)
        rw [Real.log_inv, Real.log_sqrt t0.le] at l
        have l2 : -Real.log t ≤ 2 * ((√t)⁻¹ - 1) := by linarith only [l]
        have l3 : (√t)⁻¹ - 1 ≤ (1 - t) * (√t)⁻¹ := by
          rw [show (√t)⁻¹ - 1 = (1 - √t) * (√t)⁻¹ by field_simp]
          refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 r0).le
          have := mul_le_mul_of_nonneg_left r1 r0.le
          linarith only [this, rr]
        have := mul_le_mul_of_nonneg_left (l2.trans (mul_le_mul_of_nonneg_left l3 (by norm_num : (0 : ℝ) ≤ 2))) ha.le
        linarith only [q, this]
      -- `(1 - t)^b` from below
      have kl : -Real.log (1 - t) ≤ 2 * (1 + L) * t := by
        rcases le_total t (1 / 2) with c | c
        · have l := Real.log_le_sub_one_of_pos (inv_pos.2 t1)
          rw [Real.log_inv] at l
          refine l.trans ?_
          rw [show (1 - t)⁻¹ - 1 = t * (1 - t)⁻¹ by field_simp; ring]
          have : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ t1 two_pos]; linarith only [c]
          have a1 := mul_le_mul_of_nonneg_left this t0.le
          have a2 := mul_nonneg L0 t0.le
          linarith only [a1, a2]
        · have l := Real.log_le_log y0 (by linarith only [ht.2] : 1 - x ≤ 1 - t)
          rw [eL'] at l
          have := mul_le_mul_of_nonneg_left c (by linarith only [L0] : 0 ≤ 2 * (1 + L))
          linarith only [l, this]
      have kb : 1 - b * (2 * (1 + L)) * t ≤ (1 - t) ^ b := by
        have q := Real.add_one_le_exp (Real.log (1 - t) * b)
        rw [← Real.rpow_def_of_pos t1] at q
        have := mul_le_mul_of_nonneg_left kl hb.le
        linarith only [q, this]
      have e1 : (1 - t) ^ (b - 1) = (1 - t) ^ b * (1 - t)⁻¹ := by rw [Real.rpow_sub_one t1.ne', div_eq_mul_inv]
      have P0 := Real.rpow_nonneg t0.le (a - 1)
      have A1 : t ^ a ≤ 1 := Real.rpow_le_one t0.le (by linarith only [t1]) ha.le
      have hh : t ^ (-(1 / 2) : ℝ) = (√t)⁻¹ := by rw [Real.rpow_neg t0.le, Real.sqrt_eq_rpow]
      have Y0 := inv_pos.2 t1
      have yy : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ t1.ne'
      rw [e1, hh]
      have s1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kb Y0.le) P0
      refine le_trans ?_ s1
      have e3 : t ^ (a - 1) * ((1 - b * (2 * (1 + L)) * t) * (1 - t)⁻¹) = t ^ (a - 1) + t ^ a * (1 - t)⁻¹ - b * (2 * (1 + L)) * (t ^ a * (1 - t)⁻¹) := by
        rw [← k3]; field_simp; ring
      rw [e3]
      have s2 := mul_le_mul_of_nonneg_right ka Y0.le
      have e4 : (1 - 2 * a * (1 - t) * (√t)⁻¹) * (1 - t)⁻¹ = (1 - t)⁻¹ - 2 * a * (√t)⁻¹ := by linear_combination (-(2 * a * (√t)⁻¹)) * yy
      rw [e4] at s2
      have s3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right A1 Y0.le) (by positivity : 0 ≤ b * (2 * (1 + L)))
      linarith only [s2, s3]
    have := mul_le_mul_of_nonneg_left sx (by positivity : 0 ≤ 4 * a)
    linarith only [M, this]
  have b0 : 0 ≤ b * (2 * (1 + L) * L) := by positivity
  have a2 : 0 ≤ a * Real.log x ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith only [up, lo, p1, p2, b0, a2, ha]

/-- `log(x/(1-x))`. -/
noncomputable def lgt (x : ℝ) : ℝ := Real.log x - Real.log (1 - x)

/-- **The root**: with `v = I_x(a, b)` the logarithm `log(x/(1-x))` is `v/b - (1-v)/a`, nearly. -/
theorem logit_near (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1 / 2 ^ 100) (hb1 : b ≤ 1 / 2 ^ 100) (h0 : 1 / 2 ^ 1100 ≤ x) (h1 : 1 / 2 ^ 1100 ≤ 1 - x) :
    |lgt x - (betainc a b x / b - (1 - betainc a b x) / a)| ≤ 1 / 2 ^ 77 := by
  have p : (0 : ℝ) < 1 / 2 ^ 1100 := by positivity
  have x0 := lt_of_lt_of_le p h0
  have y0 := lt_of_lt_of_le p h1
  have x1 : x < 1 := by linarith only [y0]
  have lg : ∀ {z : ℝ}, 1 / 2 ^ 1100 ≤ z → z < 1 → 0 ≤ -Real.log z ∧ -Real.log z ≤ 770 := fun {z} h h' => by
    have z0 := lt_of_lt_of_le p h
    have k := Real.log_le_log p h
    rw [one_div, Real.log_inv, Real.log_pow] at k
    have := Real.log_two_lt_d9
    push_cast at k
    have n := Real.log_nonpos z0.le h'.le
    constructor <;> linarith only [k, this, n]
  obtain ⟨l0, l1⟩ := lg h0 x1
  obtain ⟨m0, m1⟩ := lg h1 (by linarith only [x0])
  have B : ∀ {c d l m : ℝ}, 0 < c → 0 < d → c ≤ 1 / 2 ^ 100 → d ≤ 1 / 2 ^ 100 → 0 ≤ -l → -l ≤ 770 → 0 ≤ -m → -m ≤ 770 →
      c * -l ≤ 1 ∧ c * (l ^ 2 + 4) + d * (2 * (1 - m) * -m) ≤ 1 / 2 ^ 78 := fun {c d l m} c0 d0 c1 d1 l0 l1 m0 m1 => by
    have a1 := mul_le_mul c1 l1 l0 (by positivity)
    have a2 := mul_le_mul l1 l1 l0 (by norm_num)
    have a3 := mul_le_mul c1 (by linarith only [a2] : l ^ 2 + 4 ≤ 592904) (by positivity) (by positivity)
    have a4 := mul_le_mul m1 m1 m0 (by norm_num)
    have a5 : 0 ≤ 2 * (1 - m) * -m := mul_nonneg (by linarith only [m0]) m0
    have a6 := mul_le_mul d1 (by linarith only [a4, m1] : 2 * (1 - m) * -m ≤ 1187340) a5 (by positivity)
    norm_num at a1 a3 a6 ⊢
    constructor <;> linarith only [a1, a3, a6]
  obtain ⟨u1, u2⟩ := B (l := Real.log x) (m := Real.log (1 - x)) ha hb ha1 hb1 l0 l1 m0 m1
  obtain ⟨w1, w2⟩ := B (l := Real.log (1 - x)) (m := Real.log x) hb ha hb1 ha1 m0 m1 l0 l1
  have P := (iJ_logit (b := b) ha hb x0 x1 u1).trans u2
  have Q := iJ_logit (x := 1 - x) (b := a) hb ha y0 (by linarith only [x0]) w1
  rw [show 1 - (1 - x) = x by ring] at Q
  replace Q := Q.trans w2
  have P0 := iJ_pos (b := b) ha x0 x1
  have Q0 := iJ_pos (b := a) hb y0 (by linarith only [x0] : 1 - x < 1)
  have e := inc_iJ ha hb x0 x1
  have I0 : 0 ≤ betainc a b x := by rw [e]; positivity
  have I1 : betainc a b x ≤ 1 := by rw [e, div_le_one (by positivity)]; linarith only [Q0]
  rw [eq_div_iff (by positivity)] at e
  unfold lgt
  generalize betainc a b x = I at *
  generalize iJ a b x = p1 at *
  generalize iJ b a (1 - x) = q1 at *
  have E : Real.log x - Real.log (1 - x) - (I / b - (1 - I) / a) =
      I * (q1 - (1 / b + (Real.log (1 - x) - Real.log x))) - (1 - I) * (p1 - (1 / a + (Real.log x - Real.log (1 - x)))) := by
    linear_combination -e
  rw [E]
  have t1 := mul_le_mul_of_nonneg_left Q I0
  have t2 := mul_le_mul_of_nonneg_left P (by linarith only [I1] : 0 ≤ 1 - I)
  rw [← abs_of_nonneg I0, ← abs_mul, abs_of_nonneg I0] at t1
  rw [← abs_of_nonneg (by linarith only [I1] : 0 ≤ 1 - I), ← abs_mul, abs_of_nonneg (by linarith only [I1] : 0 ≤ 1 - I)] at t2
  have := abs_sub (I * (q1 - (1 / b + (Real.log (1 - x) - Real.log x)))) ((1 - I) * (p1 - (1 / a + (Real.log x - Real.log (1 - x)))))
  have n : (1 : ℝ) / 2 ^ 77 = 1 / 2 ^ 78 + 1 / 2 ^ 78 := by norm_num
  have n0 : (0 : ℝ) < 1 / 2 ^ 78 := by positivity
  rw [n]
  linarith only [t1, t2, this, n0]

end Mathri.Special.BetaincInv
