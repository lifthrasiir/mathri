/-
The formula of the first stage of the correctly rounded binary64 `tanh` (`Mathri.Sinh.tanhQuickTL`):

* `tanh_add'`: `tanh (c + R) = tanh c + (1 - tanh² c)·τ/(1 + tanh c·τ)`, `τ = tanh R`;
* `tanh_conv`: `τ` against `R·P/Q`, `P = 1 + 2w/21`, `Q = 1 + 3w/7 + w²/105`, `w = R²`, the convergent
  `R/(1 + w/(3 + w/(5 + w/7)))` of its continued fraction: within `|R|·w⁴/90000` for `|R| ≤ 1/32`.
  The numerator `sinh R·Q - R·P·cosh R` starts at `R·w⁴/99225` (`Real.exp_bound` to degree 13).
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Finset

/-- The addition formula, as a correction of `tanh c`. -/
theorem tanh_add' (c R : ℝ) : Real.tanh (c + R) =
    Real.tanh c + (1 - Real.tanh c ^ 2) * (Real.tanh R / (1 + Real.tanh c * Real.tanh R)) := by
  have hc := (Real.cosh_pos c).ne'
  have hR := (Real.cosh_pos R).ne'
  have hs := (Real.cosh_pos (c + R)).ne'
  have h1 : 1 + Real.tanh c * Real.tanh R = Real.cosh (c + R) / (Real.cosh c * Real.cosh R) := by
    rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [h1, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [Real.sinh_add, Real.cosh_add]
  ring

private noncomputable def Sd (w : ℝ) : ℝ :=
  1 + w / 6 + w ^ 2 / 120 + w ^ 3 / 5040 + w ^ 4 / 362880 + w ^ 5 / 39916800 + w ^ 6 / 6227020800
private noncomputable def Cd (w : ℝ) : ℝ :=
  1 + w / 2 + w ^ 2 / 24 + w ^ 3 / 720 + w ^ 4 / 40320 + w ^ 5 / 3628800 + w ^ 6 / 479001600

private theorem exp13 {x : ℝ} (h : |x| ≤ 1) :
    |Real.exp x - (Cd (x ^ 2) + x * Sd (x ^ 2))| ≤ |x| ^ 14 / 10 ^ 10 := by
  have e := Real.exp_bound h (n := 14) (by norm_num)
  have s1 : ∑ i ∈ range 14, x ^ i / (i.factorial : ℝ) = Cd (x ^ 2) + x * Sd (x ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, Cd, Sd]; push_cast; ring
  rw [s1] at e
  refine e.trans ?_
  have : (0 : ℝ) ≤ |x| ^ 14 := by positivity
  simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast
  nlinarith only [this]

/-- **The convergent.** -/
theorem tanh_conv {R : ℝ} (hR : |R| ≤ 1 / 32) :
    |Real.tanh R - R * (1 + 2 / 21 * R ^ 2) / (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))| ≤
      |R| * ((R ^ 2) ^ 4 / 90000) := by
  set w := R ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 1024 := by
    rw [hw, ← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg R) hR 2; norm_num at this ⊢; exact this
  have hR1 : |R| ≤ 1 := hR.trans (by norm_num)
  have e1 := exp13 hR1
  have e2 := exp13 (x := -R) (by rwa [abs_neg])
  rw [abs_neg, neg_sq, ← hw] at e2
  rw [← hw] at e1
  have h14 : |R| ^ 14 = |R| * (w ^ 4 * (w ^ 2 * |R|)) := by rw [hw, ← sq_abs R]; ring
  have hsm : w ^ 2 * |R| ≤ 1 / 2 ^ 25 := by
    have := mul_le_mul (pow_le_pow_left₀ hw0 hw1 2) hR (abs_nonneg _) (by positivity)
    norm_num at this ⊢; exact this
  have hB0 : 0 ≤ |R| * w ^ 4 := by positivity
  have h14' : |R| ^ 14 / 10 ^ 10 ≤ |R| * w ^ 4 / 10 ^ 17 := by
    have := mul_le_mul_of_nonneg_left hsm hB0
    rw [h14, show |R| * (w ^ 4 * (w ^ 2 * |R|)) = |R| * w ^ 4 * (w ^ 2 * |R|) by ring]
    linarith only [this, hB0]
  -- sinh and cosh
  set r1 := Real.sinh R - R * Sd w with hr1
  set r2 := Real.cosh R - Cd w with hr2
  have hr1b : |r1| ≤ |R| * w ^ 4 / 10 ^ 17 := by
    rw [hr1, Real.sinh_eq, show (Real.exp R - Real.exp (-R)) / 2 - R * Sd w =
      ((Real.exp R - (Cd w + R * Sd w)) - (Real.exp (-R) - (Cd w + -R * Sd w))) / 2 by ring,
      abs_div, abs_two]
    have := abs_sub (Real.exp R - (Cd w + R * Sd w)) (Real.exp (-R) - (Cd w + -R * Sd w))
    linarith only [this, e1, e2, h14']
  have hr2b : |r2| ≤ |R| * w ^ 4 / 10 ^ 17 := by
    rw [hr2, Real.cosh_eq, show (Real.exp R + Real.exp (-R)) / 2 - Cd w =
      ((Real.exp R - (Cd w + R * Sd w)) + (Real.exp (-R) - (Cd w + -R * Sd w))) / 2 by ring,
      abs_div, abs_two]
    have := abs_add_le (Real.exp R - (Cd w + R * Sd w)) (Real.exp (-R) - (Cd w + -R * Sd w))
    linarith only [this, e1, e2, h14']
  set P := 1 + 2 / 21 * w with hP
  set Q := 1 + w * (3 / 7 + 1 / 105 * w) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; have : 0 ≤ w * (3 / 7 + 1 / 105 * w) := by positivity
                         linarith only [this]
  have hQ2 : Q ≤ 2 := by rw [hQ]; nlinarith only [hw0, hw1]
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hP2 : P ≤ 2 := by rw [hP]; linarith only [hw1]
  have hc1 : 1 ≤ Real.cosh R := Real.one_le_cosh R
  have hc0 : Real.cosh R ≠ 0 := by linarith only [hc1]
  have hQ0 : Q ≠ 0 := by linarith only [hQ1]
  -- the numerator
  obtain ⟨K, hK, hKb⟩ : ∃ K : ℝ, Sd w * Q - P * Cd w = w ^ 4 * K ∧ |K| ≤ 1 / 99000 := by
    refine ⟨1 / 99225 + 1 / 2182950 * w + 1 / 113513400 * w ^ 2 + 71 / 653837184000 * w ^ 3 +
      1 / 653837184000 * w ^ 4, by rw [hP, hQ]; unfold Sd Cd; ring, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have p2 := pow_le_pow_left₀ hw0 hw1 2
    have p3 := pow_le_pow_left₀ hw0 hw1 3
    have p4 := pow_le_pow_left₀ hw0 hw1 4
    norm_num at p2 p3 p4 ⊢; linarith only [hw1, p2, p3, p4]
  have hnum : Real.tanh R - R * P / Q =
      (R * (w ^ 4 * K) + r1 * Q - R * P * r2) / (Real.cosh R * Q) := by
    have hs : Real.sinh R = R * Sd w + r1 := by rw [hr1]; ring
    have hc : Real.cosh R = Cd w + r2 := by rw [hr2]; ring
    have key : Real.sinh R * Q - R * P * Real.cosh R = R * (w ^ 4 * K) + r1 * Q - R * P * r2 := by
      rw [hs, hc, ← hK]; ring
    rw [← key, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hcQ : 1 ≤ Real.cosh R * Q := by nlinarith only [hc1, hQ1]
  have hcQ0 : 0 < Real.cosh R * Q := by linarith only [hcQ]
  rw [hnum, abs_div, abs_of_pos hcQ0, div_le_iff₀ hcQ0]
  have hw4 : |w ^ 4| ≤ w ^ 4 := (abs_of_nonneg (by positivity)).le
  have k1 : |R * (w ^ 4 * K)| ≤ |R| * (w ^ 4 * (1 / 99000)) := pm le_rfl (pm hw4 hKb)
  have k2 : |r1 * Q| ≤ |R| * w ^ 4 / 10 ^ 17 * 2 :=
    pm hr1b (by rw [abs_of_nonneg (by linarith only [hQ1])]; exact hQ2)
  have k3 : |R * P * r2| ≤ 1 * 2 * (|R| * w ^ 4 / 10 ^ 17) :=
    pm (pm hR1 (by rw [abs_of_nonneg hP0]; exact hP2)) hr2b
  have t1 := abs_sub (R * (w ^ 4 * K) + r1 * Q) (R * P * r2)
  have t2 := abs_add_le (R * (w ^ 4 * K)) (r1 * Q)
  have := mul_le_mul_of_nonneg_left hcQ (by positivity : 0 ≤ |R| * (w ^ 4 / 90000))
  linarith only [t1, t2, k1, k2, k3, this, hB0]

end Mathri.Sinh
