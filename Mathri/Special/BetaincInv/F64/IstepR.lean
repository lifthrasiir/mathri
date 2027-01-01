/-
The step from the computed difference and density (`step_all`), over the reals.
-/
module

public import Mathri.Special.BetaincInv.F64.Fwd
public import Mathri.Special.BetaincInv.IncStep
import Mathri.Special.BetaincInv.StepErr
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.Special.BetaincReg Mathri.Special.BetaincInv FloatLib.Numerics

/-- **The step**, all over the reals: `v` the computed value of the side `c`, `R` the difference, `d` the computed density, `e0` their quotient, `t` the step. -/
theorem step_all {a b x p X v E R d e0 e t n m : ℝ} (c : Bool) (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1 / 2) (r : Root a b p X) (T0 : 1 / 2 ^ 1075 ≤ sdV c p)
    (E0 : 0 ≤ E) (sl : E * (1 - x) ≤ 695 / 100 / 2 ^ 53 * dn a b x + 1 / 2 ^ 1479) (tn : sdV c (betainc a b x) * (1 - x) ≤ 16 * dn a b x + 1 / 2 ^ 1479)
    (hi : E ≤ 1 / 2 ^ 13 * betainc a b x + 1 / 2 ^ 1479) (hj : E ≤ 1 / 2 ^ 13 * (1 - betainc a b x) + 1 / 2 ^ 1479)
    (vi : sdV c (betainc a b x) ≤ 2 ^ 45 * betainc a b x + 1 / 2 ^ 1479) (vj : sdV c (betainc a b x) ≤ 2 ^ 45 * (1 - betainc a b x) + 1 / 2 ^ 1479)
    (hv : |v - sdV c (betainc a b x)| ≤ E) (hR : |R - (sdV c p - v)| ≤ 5 / 2 / 2 ^ 53 * |sdV c p - v| + 1 / 2 ^ 98 * (sdV c p + |v|) + 1 / 2 ^ 1900)
    (hd : |d - dn a b x| ≤ 1 / 2 ^ 27 * dn a b x) (he0 : |e0 - R / d| ≤ 1 / 2 ^ 53 * |R / d| + 1 / 2 ^ 1000) (he : e = if c = true then -e0 else e0)
    (e1 : |e| ≤ 1 / 2 ^ 32) (hm : m = max |a - (a + b) * x| √((a + b) * (x * (1 - x)))) (m1 : m ≤ 2 ^ 130) (y1 : m * |e| ≤ 1382 / 1000 / 2 ^ 6)
    (y2 : (m * |e|) ^ 2 * |e| ≤ 191 / 100 / 2 ^ 64) (hn : |n - (a - (a + b) * x)| ≤ (302 / 100 * m ^ 2 + 402 / 100 * m) / 2 ^ 53) (ht : |t - (e - n * e ^ 2 / 2)| ≤ 1 / 2 ^ 80) :
    |t| ≤ 1 / 2 ^ 29 ∧ |X - mv x t| ≤ 69741 / 10000 / 2 ^ 53 * x := by
  have h1 : x < 1 := by linarith only [hx]
  have w0 : 1 / 2 ≤ 1 - x := by linarith only [hx]
  have D0 := dn_pos ha hb h0 h1
  have I0 := betainc_pos ha hb h0 h1.le
  have J0 : 0 < 1 - betainc a b x := by
    have co := betainc_add_betainc ha hb h0.le h1.le
    have := betainc_pos hb ha (by linarith only [h1] : 0 < 1 - x) (by linarith only [h0])
    linarith only [co, this]
  have V0 : 0 ≤ sdV c (betainc a b x) := by cases c; exacts [I0.le, J0.le]
  have ae : |e| = |e0| := by rw [he]; cases c <;> simp
  obtain ⟨lo, q⟩ := quo_err w0 D0 T0 V0 E0 sl tn hv hR hd he0 (by rw [← ae]; exact e1)
  obtain ⟨u, hu⟩ : ∃ u, u = (p - betainc a b x) / dn a b x := ⟨_, rfl⟩
  have uD : p - betainc a b x = u * dn a b x := by rw [hu, div_mul_cancel₀ _ D0.ne']
  have sg : |e0 * dn a b x - (sdV c p - sdV c (betainc a b x))| = |e - u| * dn a b x := by
    rw [← abs_of_pos D0, ← abs_mul, abs_of_pos D0, sub_mul, ← uD, he]
    cases c
    · rfl
    · rw [← abs_neg]; congr 1; simp only [sdV, ite_true]; ring
  rw [sg, ← ae] at q
  obtain ⟨V, hV⟩ : ∃ V, V = sdV c (betainc a b x) := ⟨_, rfl⟩
  rw [← hV] at q V0 vi vj tn
  have t14 : (1 : ℝ) / 2 ^ 1479 ≤ 1 / 2 ^ 200 * dn a b x := by
    have a := mul_le_mul_of_nonneg_left lo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    have b : (1 : ℝ) / 2 ^ 1479 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 1081) := by norm_num
    exact b.trans a
  have W1 : E / dn a b x * (1 - x) ≤ 69500001 / 10000000 / 2 ^ 53 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ D0]; norm_num at sl t14 ⊢; linarith only [sl, t14, D0]
  have W0 : 0 ≤ E / dn a b x := by positivity
  have U0 : 0 ≤ V / dn a b x := by positivity
  have W2 : E / dn a b x ≤ 14 / 2 ^ 53 := by have := mul_le_mul_of_nonneg_left w0 W0; linarith only [this, W1]
  have U1 : V / dn a b x ≤ 33 := by
    have a : V / dn a b x * (1 - x) ≤ 33 / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ D0]; norm_num at tn t14 ⊢; linarith only [tn, t14, D0]
    have := mul_le_mul_of_nonneg_left w0 U0; linarith only [this, a]
  obtain ⟨n1, n2⟩ := scale_m ha hb h0 h1 hm m1 lo (by positivity) E0 hi hj W2
  obtain ⟨-, n4⟩ := scale_m ha hb h0 h1 hm m1 lo (by positivity) V0 vi vj U1
  have m0 : 0 ≤ m := by rw [hm]; exact (abs_nonneg _).trans (le_max_left _ _)
  have q' : |e - u| ≤ (1 + 1 / 2 ^ 90) * (E / dn a b x) + 1 / 2 ^ 27 * (1 + 1 / 2 ^ 20) * |e| + (1 / 2 ^ 96 * (V / dn a b x) + 1 / 2 ^ 390) := by
    refine le_of_mul_le_mul_right (q.trans (le_of_eq ?_)) D0
    have i := div_mul_cancel₀ E D0.ne'
    have j := div_mul_cancel₀ V D0.ne'
    linear_combination -(1 + 1 / 2 ^ 90) * i - 1 / 2 ^ 96 * j
  obtain ⟨o1, o2, σ, o3, o4, o5⟩ := ord2_err (N := a - (a + b) * x) w0 (by linarith only [h0]) W0 W1 (by norm_num at n1 ⊢; linarith only [n1]) (by norm_num at n2 ⊢; linarith only [n2])
    (by positivity) (by norm_num; linarith only [U1]) (by
      have i := mul_le_mul_of_nonneg_right m1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 390)
      rw [show m * (1 / 2 ^ 96 * (V / dn a b x) + 1 / 2 ^ 390) = 1 / 2 ^ 96 * (m * (V / dn a b x)) + m * (1 / 2 ^ 390) by ring]
      norm_num at i n4 ⊢; linarith only [i, n4]) q' e1 (by rw [hm]; exact le_max_left _ _) y1 y2 hn ht
  have p0 : 0 ≤ (a + b) * (x * (1 - x)) := by have : 0 < 1 - x := by linarith only [h1]
                                              positivity
  obtain ⟨k1, k2⟩ := inc_step ha hb h0 hx r (by linarith only [uD]) o1 m0 (by rw [hm]; exact le_max_left _ _) (by
    rw [← Real.sq_sqrt p0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by rw [hm]; exact le_max_right _ _) 2) o2 le_rfl o3 o4
  refine ⟨k1, k2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left o5 h0.le
  rw [show x * (1 - x) * (1 + 1 / 2 ^ 17) * (σ + 201 / 100 * ((|u| * m) ^ 2 * |u|)) = (1 + 1 / 2 ^ 17) * (x * ((1 - x) * (σ + 201 / 100 * ((|u| * m) ^ 2 * |u|)))) by ring]
  norm_num at this ⊢; linarith only [this, h0]

end Mathri.Special.BetaincInv.F64
