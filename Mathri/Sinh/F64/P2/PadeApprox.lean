/-
The Padé approximant of the binary64 `tanh_p2` (`Mathri.Sinh.F64.P2.Data`): on `[0, 9/16]`,
`tanh a` is within `a·s/2^54` of `a + a·s·P(s)/D(s)`, `s = a²` (`h2_pade_approx`).

`tanh a - a·(D + s·P)/D = (sinh a·D - a·(D + s·P)·cosh a)/(D·cosh a)`, with `D ≥ 1` and
`cosh a ≥ 1`. Taylor's polynomials of `e^±a` to degree 19 (`Real.exp_bound`) write the numerator as
`a·s·E(s)` (`Mathri.Sinh.F64.P2.PadeCert.padeE_eq`, `|E| ≤ 2^-55`) and remainders of order `a^20`.
-/
module

public import Mathri.Sinh.F64.P2.PadeCert
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Sinh.F64.P2.Data Mathri.Sinh.F64.P2.PadeCert Finset

set_option exponentiation.threshold 2000

private theorem h2_exp19 {x : ℝ} (h : |x| ≤ 1) :
    |Real.exp x - (hb Cs (x ^ 2) + x * hb Sd (x ^ 2))| ≤ |x| ^ 20 / 2 ^ 61 := by
  have e := Real.exp_bound h (n := 20) (by norm_num)
  have s1 : ∑ i ∈ range 20, x ^ i / (i.factorial : ℝ) = hb Cs (x ^ 2) + x * hb Sd (x ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, hb, Cs, Sd]; push_cast; ring
  rw [s1] at e
  refine e.trans ?_
  have : (0 : ℝ) ≤ |x| ^ 20 := by positivity
  simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The approximant** on `[0, 9/16]`. -/
theorem h2_pade_approx {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 9 / 16) :
    |Real.tanh a - (a + a * a ^ 2 * (hb Pl (a ^ 2) / hb Dl (a ^ 2)))| ≤ a * a ^ 2 / 2 ^ 54 := by
  set s := a ^ 2 with hsd
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 81 / 256 := by rw [hsd]; nlinarith
  have hD1 : 1 ≤ hb Dl s := by
    simp only [hb, Dl, vD1, vD2, vD3, vD4]; push_cast
    have : 0 ≤ s * ((4238682002231055 / 9007199254740992 : ℝ) + s * ((1978051601041159 /
        72057594037927936 : ℝ) + s * ((3709752453234701 / 9223372036854775808 : ℝ) + s *
        ((6166861220961581 / 4722366482869645213696 : ℝ) + s * 0)))) := by positivity
    linarith only [this]
  have hDa : |hb Dl s| ≤ 6 / 5 := (hb_abs_le Dl hs0 (b := 81 / 256) (by push_cast; exact hs1)).trans
    (by simp only [hbAbs, Dl, vD1, vD2, vD3, vD4]; norm_num)
  have hPa : |hb Pl s| ≤ 7 / 20 := (hb_abs_le Pl hs0 (b := 81 / 256) (by push_cast; exact hs1)).trans
    (by simp only [hbAbs, Pl, vP0, vP1, vP2, vP3]; norm_num)
  have hEa : |hb E s| ≤ 1 / 2 ^ 55 := (hb_abs_le E hs0 (b := 81 / 256) (by push_cast; exact hs1)).trans
    (by have := (Rat.cast_le (K := ℝ)).2 padeE_le; push_cast at this ⊢; exact this)
  have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have e1 := h2_exp19 ha1
  have e2 := h2_exp19 (x := -a) (by rwa [abs_neg])
  rw [abs_neg, neg_sq, ← hsd] at e2
  rw [← hsd] at e1
  rw [abs_of_nonneg h0] at e1 e2
  -- sinh = a·Sd + r1, cosh = Cs + r2
  set r1 := Real.sinh a - a * hb Sd s with hr1
  set r2 := Real.cosh a - hb Cs s with hr2
  have hr1b : |r1| ≤ a ^ 20 / 2 ^ 61 := by
    rw [hr1, Real.sinh_eq]
    have e : (Real.exp a - Real.exp (-a)) / 2 - a * hb Sd s =
        ((Real.exp a - (hb Cs s + a * hb Sd s)) - (Real.exp (-a) - (hb Cs s + -a * hb Sd s))) / 2 := by
      ring
    rw [e, abs_div, abs_two]
    have := abs_sub (Real.exp a - (hb Cs s + a * hb Sd s)) (Real.exp (-a) - (hb Cs s + -a * hb Sd s))
    linarith only [this, e1, e2]
  have hr2b : |r2| ≤ a ^ 20 / 2 ^ 61 := by
    rw [hr2, Real.cosh_eq]
    have e : (Real.exp a + Real.exp (-a)) / 2 - hb Cs s =
        ((Real.exp a - (hb Cs s + a * hb Sd s)) + (Real.exp (-a) - (hb Cs s + -a * hb Sd s))) / 2 := by
      ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (Real.exp a - (hb Cs s + a * hb Sd s)) (Real.exp (-a) - (hb Cs s + -a * hb Sd s))
    linarith only [this, e1, e2]
  -- the numerator
  have hc1 : 1 ≤ Real.cosh a := Real.one_le_cosh a
  have hD0 : 0 < hb Dl s := by linarith only [hD1]
  have hnum : Real.tanh a - (a + a * s * (hb Pl s / hb Dl s)) =
      (a * s * hb E s + r1 * hb Dl s - a * (hb Dl s + s * hb Pl s) * r2) /
        (Real.cosh a * hb Dl s) := by
    have hE := padeE_eq s
    have hs : Real.sinh a = a * hb Sd s + r1 := by rw [hr1]; ring
    have hc : Real.cosh a = hb Cs s + r2 := by rw [hr2]; ring
    have key : Real.sinh a * hb Dl s - a * (hb Dl s + s * hb Pl s) * Real.cosh a =
        a * s * hb E s + r1 * hb Dl s - a * (hb Dl s + s * hb Pl s) * r2 := by
      rw [hs, hc]; linear_combination a * hE
    rw [← key, Real.tanh_eq_sinh_div_cosh]
    have hc0 : Real.cosh a ≠ 0 := by linarith only [hc1]
    field_simp
  rw [hnum, abs_div, abs_of_pos (mul_pos (by linarith only [hc1]) hD0),
    div_le_iff₀ (mul_pos (by linarith only [hc1]) hD0)]
  -- bounds
  have hsa : |s| ≤ 81 / 256 := by rw [abs_of_nonneg hs0]; exact hs1
  have k1 : |a * s * hb E s| ≤ a * s * (1 / 2 ^ 55) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg h0 hs0)]; exact mul_le_mul_of_nonneg_left hEa (by positivity)
  have k2 : |r1 * hb Dl s| ≤ a ^ 20 / 2 ^ 61 * (6 / 5) := pm hr1b hDa
  have hN : |hb Dl s + s * hb Pl s| ≤ 6 / 5 + 81 / 256 * (7 / 20) :=
    (abs_add_le _ _).trans (add_le_add hDa (pm hsa hPa))
  have k3 : |a * (hb Dl s + s * hb Pl s) * r2| ≤ 1 * (6 / 5 + 81 / 256 * (7 / 20)) * (a ^ 20 / 2 ^ 61) :=
    pm (pm ha1 hN) hr2b
  have ha20 : a ^ 20 ≤ a * s * (1 / 2 ^ 8) := by
    have : a ^ 17 ≤ (9 / 16) ^ 17 := pow_le_pow_left₀ h0 h1 17
    have e : a ^ 20 = a * s * a ^ 17 := by rw [hsd]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) (by positivity)
  have hcD : a * s * 1 ≤ a * s * (Real.cosh a * hb Dl s) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hc1, hD1]) (by positivity)
  have t1 := abs_sub (a * s * hb E s + r1 * hb Dl s) (a * (hb Dl s + s * hb Pl s) * r2)
  have t2 := abs_add_le (a * s * hb E s) (r1 * hb Dl s)
  have hfin : a * s * (1 / 2 ^ 54) ≤ a * s / 2 ^ 54 * (Real.cosh a * hb Dl s) := by
    have := hcD; rw [mul_one] at this
    have e : a * s / 2 ^ 54 * (Real.cosh a * hb Dl s) = (a * s * (Real.cosh a * hb Dl s)) / 2 ^ 54 := by
      ring
    rw [e]; linarith only [this]
  have has0 : 0 ≤ a * s := by positivity
  rw [show a * a ^ 2 = a * s by rw [hsd]]
  linarith only [t1, t2, k1, k2, k3, ha20, hfin, has0]

end Mathri.Sinh
