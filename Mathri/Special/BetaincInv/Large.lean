/-
The root for large parameters: with both of them at least `2^120` it is the mean (`mean_root`); a much larger one can be scaled together with the distance of the
root to the end (`scale_root`).
-/
module

public import Mathri.Special.BetaincInv.LimR
import Mathri.Special.BetaincReg.Loss
import Mathri.Special.BetaincReg.F64.Chern
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 FloatLib.Numerics Set
open ProbabilityTheory (beta beta_pos)

set_option exponentiation.threshold 2000

variable {A B a b p x : ℝ}

/-- `U - log(1 + U)` past `T = 2^-54` on either side. -/
private theorem past {U : ℝ} (h : -1 < U) (hU : 1 / 2 ^ 54 ≤ |U|) : 800 / 2 ^ 120 ≤ U - Real.log (1 + U) := by
  have key : ∀ T : ℝ, |T| = 1 / 2 ^ 54 → 0 ≤ (U - T) * T → 800 / 2 ^ 120 ≤ U - Real.log (1 + U) := fun T hT s => by
    have t1 : |T| < 1 := by rw [hT]; norm_num
    have tb := abs_le.1 hT.le
    have p1 : 0 < 1 + T := by linarith only [tb.1, (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2)]
    have p2 : 0 < 1 + U := by linarith only [h]
    have b := Real.abs_log_sub_add_sum_range_le (x := -T) (by rw [abs_neg]; exact t1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, hT] at b
    norm_num at b
    have sq : T ^ 2 = 1 / 2 ^ 108 := by rw [← sq_abs, hT]; norm_num
    rw [sq] at b
    have m : T - Real.log (1 + T) ≤ U - Real.log (1 + U) := by
      have e := Real.log_le_sub_one_of_pos (div_pos p2 p1)
      rw [Real.log_div p2.ne' p1.ne'] at e
      have g : (1 + U) / (1 + T) - 1 ≤ U - T := by
        rw [show (1 + U) / (1 + T) - 1 = (U - T) / (1 + T) by field_simp; ring, div_le_iff₀ p1]; linarith only [s]
      linarith only [e, g]
    have b2 := (abs_le.1 b).2
    refine le_trans ?_ m
    norm_num at b2 ⊢
    linarith only [b2]
  rcases le_total 0 U with c | c
  · rw [abs_of_nonneg c] at hU
    exact key (1 / 2 ^ 54) (abs_of_pos (by positivity)) (mul_nonneg (by linarith only [hU]) (by positivity))
  · rw [abs_of_nonpos c] at hU
    exact key (-(1 / 2 ^ 54)) (by rw [abs_neg, abs_of_pos (by positivity)]) (mul_nonneg_of_nonpos_of_nonpos (by linarith only [hU]) (neg_nonpos.2 (by positivity)))

private theorem sml {n : ℕ} (hn : n ≤ 1100) : Real.exp (-800) < 1 / 2 ^ n := by
  have l2 := Real.log_two_lt_d9
  rw [show (1 : ℝ) / 2 ^ n = Real.exp (-(n * Real.log 2)) by rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div], Real.exp_lt_exp]
  have : (n : ℝ) ≤ 1100 := by exact_mod_cast hn
  have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Real.log 2)
  linarith only [this, l2]

private theorem mean1 (ha : 2 ^ 120 ≤ a) (hb : 2 ^ 120 ≤ b) (r : Root a b p x) (p0 : 1 / 2 ^ 1075 ≤ p) (h : (a + b) * x ≤ a) :
    |x - a / (a + b)| ≤ 1 / 2 ^ 54 * (a / (a + b)) ∧ |x - a / (a + b)| ≤ 1 / 2 ^ 54 * (b / (a + b)) := by
  obtain ⟨h0, h1, e⟩ := r
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have s0 := add_pos a0 b0
  have C := inc_chern a0 b0 h0 h
  rw [e] at C
  have P : lPhi a b ((a + b) * x - a) < 800 := by
    by_contra c
    have := Real.exp_le_exp.2 (neg_le_neg (not_lt.1 c))
    linarith only [this, C, p0, sml (n := 1075) (by norm_num)]
  obtain ⟨D, hD⟩ : ∃ D, D = (a + b) * x - a := ⟨_, rfl⟩
  rw [← hD] at P
  have q1 := mul_pos s0 h0
  have q2 := mul_pos s0 (by linarith only [h1] : 0 < 1 - x)
  have u1 : -1 < D / a := by rw [lt_div_iff₀ a0]; linarith only [hD, q1]
  have u2 : -1 < -D / b := by rw [lt_div_iff₀ b0]; linarith only [hD, q2]
  have g : ∀ {U : ℝ}, -1 < U → 0 ≤ U - Real.log (1 + U) := fun {U} h => by
    have := Real.log_le_sub_one_of_pos (by linarith only [h] : 0 < 1 + U); linarith only [this]
  unfold lPhi at P
  have g1 := mul_nonneg a0.le (g u1)
  have g2 := mul_nonneg b0.le (g u2)
  have n : (2 : ℝ) ^ 120 * (800 / 2 ^ 120) = 800 := by norm_num
  have w1 : |D / a| < 1 / 2 ^ 54 := by
    by_contra c
    have := mul_le_mul ha (past u1 (not_lt.1 c)) (by positivity) a0.le
    linarith only [this, n, P, g2]
  have w2 : |-D / b| < 1 / 2 ^ 54 := by
    by_contra c
    have := mul_le_mul hb (past u2 (not_lt.1 c)) (by positivity) b0.le
    linarith only [this, n, P, g1]
  have e1 : x - a / (a + b) = D / a * (a / (a + b)) := by rw [hD]; field_simp
  have e2 : x - a / (a + b) = -(-D / b * (b / (a + b))) := by rw [hD]; field_simp
  constructor
  · rw [e1, abs_mul, abs_of_pos (div_pos a0 s0)]; exact mul_le_mul_of_nonneg_right w1.le (div_pos a0 s0).le
  · rw [e2, abs_neg, abs_mul, abs_of_pos (div_pos b0 s0)]; exact mul_le_mul_of_nonneg_right w2.le (div_pos b0 s0).le

/-- **The mean.** -/
theorem mean_root (ha : 2 ^ 120 ≤ a) (hb : 2 ^ 120 ≤ b) (r : Root a b p x) (p0 : 1 / 2 ^ 1075 ≤ p) (p1 : 1 / 2 ^ 1075 ≤ 1 - p) :
    |x - a / (a + b)| ≤ 1 / 2 ^ 54 * (a / (a + b)) ∧ |1 - x - b / (a + b)| ≤ 1 / 2 ^ 54 * (b / (a + b)) := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have e : 1 - x - b / (a + b) = -(x - a / (a + b)) := by field_simp; ring
  rcases le_total ((a + b) * x) a with c | c
  · obtain ⟨h1, h2⟩ := mean1 ha hb r p0 c
    exact ⟨h1, by rw [e, abs_neg]; exact h2⟩
  · obtain ⟨h1, h2⟩ := mean1 hb ha (r.symm a0 b0) p1 (by linarith only [c])
    rw [add_comm b a, e, abs_neg] at h1 h2
    exact ⟨h2, by rw [e, abs_neg]; exact h1⟩

/-! ## The scaling -/

private theorem lgam (hA : 1 < A) (hB : 0 < B) : B * Real.log (A - 1) ≤ Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) ∧
    Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) ≤ B * Real.log (A + B) := by
  have C := Real.convexOn_log_Gamma
  have m : ∀ {z : ℝ}, 0 < z → z ∈ Ioi (0 : ℝ) := fun h => h
  have A1 : 0 < A - 1 := by linarith only [hA]
  have AB : 0 < A + B := by linarith only [hA, hB]
  have h1 := C.slope_mono_adjacent (x := A - 1) (y := A) (z := A + B) (m A1) (m AB) (by linarith only) (by linarith only [hB])
  have h2 := C.slope_mono_adjacent (x := A) (y := A + B) (z := A + B + 1) (m (by linarith only [hA])) (m (by linarith only [AB])) (by linarith only [hB]) (by
    linarith only)
  simp only [Function.comp_apply] at h1 h2
  have g1 : Real.log (Real.Gamma A) = Real.log (A - 1) + Real.log (Real.Gamma (A - 1)) := by
    have := Real.Gamma_add_one A1.ne'
    rw [sub_add_cancel] at this
    rw [this, Real.log_mul A1.ne' (Real.Gamma_pos_of_pos A1).ne']
  have g2 : Real.log (Real.Gamma (A + B + 1)) = Real.log (A + B) + Real.log (Real.Gamma (A + B)) := by
    rw [Real.Gamma_add_one AB.ne', Real.log_mul AB.ne' (Real.Gamma_pos_of_pos AB).ne']
  rw [g1, show A - (A - 1) = 1 by ring, div_one, add_sub_cancel_right, add_sub_cancel_left, le_div_iff₀ hB] at h1
  rw [g2, show A + B + 1 - (A + B) = 1 by ring, div_one, add_sub_cancel_right, add_sub_cancel_left, div_le_iff₀ hB] at h2
  rw [g1]
  exact ⟨by linarith only [h1], by linarith only [h2, g1]⟩

/-- The tail, by the exponential moment. -/
private theorem tail (hA : 100 ≤ A) (hB : 0 < B) (BA : B ≤ A / 2) (h0 : 0 < x) (h1 : x < 1) : betainc A B x ≤ Real.exp (B * Real.log 4) * x ^ (A / 2) := by
  have A0 : 0 < A := by linarith only [hA]
  have A2 : 0 < A / 2 := by positivity
  have b1 := beta_pos A0 hB
  have b2 := beta_pos A2 hB
  obtain ⟨M, hM⟩ : ∃ M, M = beta (A / 2) B / beta A B := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have X0 := Real.rpow_pos_of_pos h0 (A / 2)
  have key : betainc A B x ≤ M * x ^ (A / 2) * betainc (A / 2) B x := by
    have d : ∀ t ∈ interior (Icc 0 x), HasDerivAt (fun t => M * x ^ (A / 2) * betainc (A / 2) B t - betainc A B t)
        (M * x ^ (A / 2) * (dn (A / 2) B t / (t * (1 - t))) - dn A B t / (t * (1 - t))) t := fun t ht => by
      rw [interior_Icc] at ht
      exact ((inc_der A2 ht.1 (ht.2.trans h1)).const_mul _).sub (inc_der A0 ht.1 (ht.2.trans h1))
    have m : MonotoneOn (fun t => M * x ^ (A / 2) * betainc (A / 2) B t - betainc A B t) (Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      ((continuousOn_const.mul (inc_cont (b := B) A2 h0.le h1)).sub (inc_cont (b := B) A0 h0.le h1))
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(d t ht).deriv]
        rw [interior_Icc] at ht
        have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
        have e : t ^ A = t ^ (A / 2) * t ^ (A / 2) := by rw [← Real.rpow_add ht.1, add_halves]
        have c := sub_nonneg.2 (Real.rpow_le_rpow ht.1.le ht.2.le A2.le)
        have p := Real.rpow_pos_of_pos ht.1 (A / 2)
        have p2 := Real.rpow_pos_of_pos t1 B
        have t0 := ht.1
        rw [show M * x ^ (A / 2) * (dn (A / 2) B t / (t * (1 - t))) - dn A B t / (t * (1 - t)) =
          t ^ (A / 2) * (1 - t) ^ B / beta A B * (x ^ (A / 2) - t ^ (A / 2)) / (t * (1 - t)) by rw [dn, dn, e, hM]; field_simp]
        positivity
    have := m ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
    simp only [betainc_zero] at this
    linarith only [this]
  have one := betainc_le_one (a := A / 2) (b := B) A2 hB h0.le h1.le
  have hM2 : M ≤ Real.exp (B * Real.log 4) := by
    have g1 := Real.Gamma_pos_of_pos A0
    have g2 := Real.Gamma_pos_of_pos hB
    have g3 := Real.Gamma_pos_of_pos (add_pos A0 hB)
    have g4 := Real.Gamma_pos_of_pos A2
    have g5 := Real.Gamma_pos_of_pos (add_pos A2 hB)
    have k1 := (lgam (by linarith only [hA] : 1 < A) hB).2
    have k2 := (lgam (by linarith only [hA] : 1 < A / 2) hB).1
    have e : Real.log M = Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) - (Real.log (Real.Gamma (A / 2 + B)) - Real.log (Real.Gamma (A / 2))) := by
      rw [hM, beta, beta, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) g5.ne', Real.log_div (by positivity) g3.ne',
        Real.log_mul g4.ne' g2.ne', Real.log_mul g1.ne' g2.ne']
      ring
    have k3 : Real.log (A + B) ≤ Real.log (A / 2 - 1) + Real.log 4 := by
      rw [← Real.log_mul (by linarith only [hA]) (by norm_num)]
      exact Real.log_le_log (by linarith only [A0, hB]) (by linarith only [hA, BA])
    have k4 := mul_le_mul_of_nonneg_left k3 hB.le
    rw [← Real.log_le_iff_le_exp M0]
    linarith only [e, k1, k2, k4]
  have f1 := mul_le_mul_of_nonneg_left one (mul_pos M0 X0).le
  have f2 := mul_le_mul_of_nonneg_right hM2 X0.le
  linarith only [key, f1, f2]

/-- The root is near its end. -/
private theorem w_small {w q : ℝ} (hA : B + 1000 ≤ A / 2 ^ 70) (hB : 0 < B) (hw : 0 < w) (e : betainc B A (1 - Real.exp (-w)) = q) (hq : 1 / 2 ^ 1075 ≤ 1 - q) :
    w ≤ 1 / 2 ^ 68 := by
  have A0 : 0 < A := by linarith only [hA, hB]
  have A1 : 100 ≤ A := by linarith only [hA, hB]
  have E1 : Real.exp (-w) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith only [hw])
  have s := betainc_add_betainc (a := B) (b := A) (x := 1 - Real.exp (-w)) hB A0 (by linarith only [E1]) (by linarith only [Real.exp_pos (-w)])
  rw [e, sub_sub_cancel] at s
  have T := tail A1 hB (by linarith only [hA, A0]) (Real.exp_pos (-w)) E1
  rw [← Real.exp_mul, ← Real.exp_add] at T
  have l4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith only [this]
  have k := mul_le_mul_of_nonneg_left l4 hB.le
  by_contra c
  have c := mul_lt_mul_of_pos_left (not_le.1 c) A0
  have := Real.exp_le_exp.2 (by linarith only [k, c, hA, hB] : B * Real.log 4 + -w * (A / 2) ≤ -800)
  linarith only [this, T, s, hq, sml (n := 1075) (by norm_num)]

/-- **The root scales** with the larger parameter: `A₁ y₁ = A₂ y₂`. -/
theorem scale_root {A₁ A₂ y₁ y₂ q : ℝ} (h : A₁ ≤ A₂) (hA : B + 1000 ≤ A₁ / 2 ^ 70) (hB : 0 < B) (r1 : Root B A₁ q y₁) (r2 : Root B A₂ q y₂)
    (hq : 1 / 2 ^ 1075 ≤ 1 - q) : |A₁ / A₂ * y₁ - y₂| ≤ 1 / 2 ^ 64 * y₂ ∧ y₁ ≤ 1 / 2 ^ 68 ∧ y₂ ≤ 1 / 2 ^ 68 := by
  obtain ⟨p1, l1, e1⟩ := r1
  obtain ⟨p2, l2, e2⟩ := r2
  have a1 : 1 ≤ A₁ := by linarith only [hA, hB]
  have a2 : 0 < A₂ := by linarith only [a1, h]
  have mk : ∀ {y : ℝ}, 0 < y → y < 1 → ∃ w, 0 < w ∧ 1 - Real.exp (-w) = y ∧ y ≤ w ∧ w - w ^ 2 ≤ y := fun {y} h0 h1 => by
    have z : 0 < 1 - y := by linarith only [h1]
    have w0 : 0 < -Real.log (1 - y) := by linarith only [Real.log_neg z (by linarith only [h0])]
    refine ⟨-Real.log (1 - y), w0, by rw [neg_neg, Real.exp_log z]; ring, by linarith only [Real.log_le_sub_one_of_pos z], ?_⟩
    have g := Real.add_one_le_exp (-Real.log (1 - y))
    rw [Real.exp_neg, Real.exp_log z, inv_eq_one_div, le_div_iff₀ z] at g
    have k : -Real.log (1 - y) * (1 - y) ≤ y := by linarith only [g]
    have m := mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_sub_one_of_pos z] : y ≤ -Real.log (1 - y)) w0.le
    linarith only [k, m]
  obtain ⟨w₁, w1, f1, g1, k1⟩ := mk p1 l1
  obtain ⟨w₂, w2, f2, g2, k2⟩ := mk p2 l2
  rw [← f1] at e1
  rw [← f2] at e2
  have s1 := w_small hA hB w1 e1 hq
  have s2 := w_small (hA.trans (div_le_div_of_nonneg_right h (by positivity))) hB w2 e2 hq
  have W := abs_le.1 (root_w a1 h hB w1 w2 e1 e2)
  have cB : |B - 1| ≤ A₁ / 2 ^ 70 := by rw [abs_le]; constructor <;> linarith only [hA, hB]
  have c := mul_le_mul_of_nonneg_right cB w1.le
  have A0 : 0 < A₁ := by linarith only [a1]
  have t1 := mul_pos A0 w1
  have t2 := mul_pos a2 w2
  have q1 := mul_le_mul_of_nonneg_left s1 t1.le
  have q2 := mul_le_mul_of_nonneg_left s2 t2.le
  have v1 := mul_le_mul_of_nonneg_left k1 A0.le
  have v2 := mul_le_mul_of_nonneg_left k2 a2.le
  have v3 := mul_le_mul_of_nonneg_left g1 A0.le
  have v4 := mul_le_mul_of_nonneg_left g2 a2.le
  have key : |A₁ * y₁ - A₂ * y₂| ≤ 1 / 2 ^ 64 * (A₂ * y₂) := by
    rw [abs_le]; constructor <;> linarith only [W.1, W.2, c, q1, q2, v1, v2, v3, v4, t1, t2]
  refine ⟨?_, g1.trans s1, g2.trans s2⟩
  rw [show A₁ / A₂ * y₁ - y₂ = (A₁ * y₁ - A₂ * y₂) / A₂ by field_simp, abs_div, abs_of_pos a2, div_le_iff₀ a2]
  linarith only [key]

end Mathri.Special.BetaincInv
