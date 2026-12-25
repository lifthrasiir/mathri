/-
`Mathri.Special.Logistic.ltQ L y` within 4 ulps of `|logit y|` (`ltQ_ulp`): from `1/4` on the operands of the
quotient are exact; below, the quotient is at least `2`, where `log(1 + t)` passes on `5/8` of a
relative error.
-/
module

public import Mathri.Special.Logistic.F64.Ulp
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `logit` -/

/-- **`ltQ` is `|logit|`** within 4 ulps, for `2^-1000 ≤ y < 1`, `y ≠ 1/2`. -/
theorem ltQ_ulp {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) {y : Binary64}
    (hy : Fin64 y) (h0 : 1 / 2 ^ 1000 ≤ val y) (h1 : val y < 1) (hh : val y ≠ 1 / 2) :
    Fin64 (ltQ L y) ∧ |val (ltQ L y) - (|logit (val y)|)| ≤ 2 ^ (2 : ℤ) * ulp |logit (val y)| := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨c1, c2⟩ := half_spec
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) h0
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  -- `2y` is exact
  have f2 : Fin64 (y + y) := add_fin hy hy (by
    rw [abs_of_pos (by linarith only [y0])]; linarith only [h1, big])
  have v2 : val (y + y) = 2 * val y := by
    rw [add_exact f2 (by
      obtain ⟨m, e, hx, hm, he⟩ := onGrid_val hy
      refine ⟨m, e + 1, ?_, hm, by omega⟩
      rw [hx, zpow_add_one₀ (by norm_num)]; ring)]
    ring
  -- an exact quotient's operands, and the quotient
  have quot : ∀ {a b : Binary64}, Fin64 a → Fin64 b → 1 / 2 ^ 60 ≤ val a → val a ≤ 1 →
      1 / 4 / 2 ^ 60 ≤ val b → val b ≤ 1 →
      Fin64 (L (a / b)) ∧ |val (L (a / b)) - Real.log (1 + val a / val b)| ≤
        2 ^ (2 : ℤ) * ulp (Real.log (1 + val a / val b)) := by
    intro a b fa fb a1 a2 b1 b2
    have ap : 0 < val a := lt_of_lt_of_le (by positivity) a1
    have bp : 0 < val b := lt_of_lt_of_le (by positivity) b1
    have qp : 0 < val a / val b := by positivity
    obtain ⟨qf, qv⟩ := div_rel fa fb bp.ne'
      (by rw [abs_of_pos qp, le_div_iff₀ bp]
          have : (1 : ℝ) / 2 ^ 1000 * val b ≤ 1 / 2 ^ 1000 * 1 :=
            mul_le_mul_of_nonneg_left b2 (by positivity)
          have h3 : (1 : ℝ) / 2 ^ 1000 * 1 ≤ 1 / 2 ^ 60 := by norm_num
          linarith only [this, h3, a1])
      (by rw [abs_of_pos qp, div_le_iff₀ bp]
          have := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
          have h3 : (1 : ℝ) ≤ 2 ^ 1023 * (1 / 4 / 2 ^ 60) := by norm_num
          linarith only [this, h3, a2])
    rw [abs_of_pos qp] at qv
    exact L_ulp_rel hL qf qp (by norm_num) (by norm_num) qv (by
      rw [one_mul]; exact div_le_log1p qp.le) (by norm_num)
  unfold ltQ
  by_cases hq : 1 / 4 ≤ val y
  · obtain ⟨n, hn⟩ := grid_quarter hy hq
    have n1 : (n : ℝ) < 2 ^ 54 := by linarith only [hn, h1]
    have n1' : n < 2 ^ 54 := by exact_mod_cast n1
    have n0 : (2 : ℝ) ^ 52 ≤ n := by linarith only [hn, hq]
    have n0' : 2 ^ 52 ≤ n := by exact_mod_cast n0
    have nh : n ≠ 2 ^ 53 := by
      rintro rfl; apply hh; rw [hn]; norm_num
    by_cases hlt : val y < 1 / 2
    · rw [ite_eq_left (decide_eq_true ((lt_iff hy c1).2 (by rw [c2]; exact hlt)))]
      have n2 : (n : ℝ) < 2 ^ 53 := by linarith only [hn, hlt]
      have n2' : n + 1 ≤ 2 ^ 53 := by have : n < 2 ^ 53 := by exact_mod_cast n2
                                      omega
      have n2'' : (n : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast n2'
      have ee : val (f64w 0x3ff0000000000000) - val (y + y) = 1 - 2 * val y := by rw [o2, v2]
      have nf : Fin64 (f64w 0x3ff0000000000000 - (y + y)) := sub_fin o1 f2 (by
        rw [ee, abs_of_pos (by linarith only [hlt])]; linarith only [y0, big])
      have nv : val (f64w 0x3ff0000000000000 - (y + y)) = 1 - 2 * val y := by
        rw [sub_exact nf (by
          rw [ee]; refine ⟨2 ^ 53 - n, -53, by rw [hn]; push_cast; norm_num; ring, ?_, by norm_num⟩
          rw [abs_lt]; constructor <;> omega), ee]
      have := quot nf hy (by rw [nv, hn]; linarith only [n2''])
        (by rw [nv]; linarith only [y0]) (le_trans (by norm_num) hq) h1.le
      rw [nv] at this
      have hneg : 0 < Real.log (1 + (1 - 2 * val y) / val y) :=
        Real.log_pos (by have : 0 < (1 - 2 * val y) / val y := div_pos (by linarith only [hlt]) y0
                         linarith only [this])
      rw [logit_lo y0 h1, abs_neg, abs_of_pos hneg]
      exact this
    · rw [ite_eq_right (by
        rw [decide_eq_true_eq]
        exact fun h => hlt (by have := (lt_iff hy c1).1 h; rwa [c2] at this))]
      have hgt : 1 / 2 < val y := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hh)
      have n2 : (2 : ℝ) ^ 53 < n := by linarith only [hn, hgt]
      have n2' : 2 ^ 53 + 1 ≤ n := by have : 2 ^ 53 < n := by exact_mod_cast n2
                                      omega
      have n2'' : (2 : ℝ) ^ 53 + 1 ≤ n := by exact_mod_cast n2'
      have n3 : (n : ℝ) + 1 ≤ 2 ^ 54 := by exact_mod_cast n1'
      have ee : val (y + y) - val (f64w 0x3ff0000000000000) = 2 * val y - 1 := by rw [o2, v2]
      have nf : Fin64 ((y + y) - f64w 0x3ff0000000000000) := sub_fin f2 o1 (by
        rw [ee, abs_of_pos (by linarith only [hgt])]; linarith only [h1, big])
      have nv : val ((y + y) - f64w 0x3ff0000000000000) = 2 * val y - 1 := by
        rw [sub_exact nf (by
          rw [ee]; refine ⟨n - 2 ^ 53, -53, by rw [hn]; push_cast; norm_num; ring, ?_, by norm_num⟩
          rw [abs_lt]; constructor <;> omega), ee]
      have ed : val (f64w 0x3ff0000000000000) - val y = 1 - val y := by rw [o2]
      have df : Fin64 (f64w 0x3ff0000000000000 - y) := sub_fin o1 hy (by
        rw [ed, abs_of_pos (by linarith only [h1])]; linarith only [y0, big])
      have dv : val (f64w 0x3ff0000000000000 - y) = 1 - val y := by
        rw [sub_exact df (by
          rw [ed]; refine ⟨2 ^ 54 - n, -54, by rw [hn]; push_cast; norm_num; ring, ?_, by norm_num⟩
          rw [abs_lt]; constructor <;> omega), ed]
      have := quot nf df (by rw [nv, hn]; linarith only [n2'']) (by rw [nv]; linarith only [h1])
        (by rw [dv, hn]; linarith only [n3]) (by rw [dv]; linarith only [y0])
      rw [nv, dv] at this
      have hpos : 0 < Real.log (1 + (2 * val y - 1) / (1 - val y)) :=
        Real.log_pos (by
          have : 0 < (2 * val y - 1) / (1 - val y) :=
            div_pos (by linarith only [hgt]) (by linarith only [h1])
          linarith only [this])
      rw [logit_hi h1, abs_of_pos hpos]
      exact this
  · push Not at hq
    have hlt : val y < 1 / 2 := by linarith only [hq]
    rw [ite_eq_left (decide_eq_true ((lt_iff hy c1).2 (by rw [c2]; exact hlt)))]
    have np : 0 < 1 - 2 * val y := by linarith only [hlt]
    obtain ⟨nf, nv⟩ := sub_rel o1 f2
      (by rw [o2, v2, abs_of_pos np]
          exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2) (by linarith only [hq]))
      (by rw [o2, v2, abs_of_pos np]
          exact le_trans (by linarith only [y0]) (by norm_num : (1 : ℝ) ≤ 2 ^ 1023))
    rw [o2, v2, abs_of_pos np] at nv
    set a := f64w 0x3ff0000000000000 - (y + y)
    have na := abs_le.1 nv
    have a1 : 1 / 4 ≤ val a := by have := na.1; norm_num at this; linarith only [this, hq, y0]
    have a2 : val a ≤ 2 := by have := na.2; norm_num at this; linarith only [this, hq, y0]
    have qp : 0 < val a / val y := div_pos (by linarith only [a1]) y0
    obtain ⟨qf, qv⟩ := div_rel nf hy y0.ne'
      (by rw [abs_of_pos qp, le_div_iff₀ y0]
          have : (1 : ℝ) / 2 ^ 1000 * val y ≤ 1 / 2 ^ 1000 * 1 :=
            mul_le_mul_of_nonneg_left h1.le (by positivity)
          have h3 : (1 : ℝ) / 2 ^ 1000 * 1 ≤ 1 / 4 := by norm_num
          linarith only [this, h3, a1])
      (by rw [abs_of_pos qp, div_le_iff₀ y0]
          have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
          have h3 : (2 : ℝ) ≤ 2 ^ 1023 * (1 / 2 ^ 1000) := by norm_num
          linarith only [this, h3, a2])
    have hr := quot_real np y0 nv (by rw [sub_self, abs_zero]; positivity) qv
    have t2 : 2 ≤ (1 - 2 * val y) / val y := by
      rw [le_div_iff₀ y0]; linarith only [hq]
    have := L_ulp_rel hL qf (by linarith only [t2]) (by norm_num) (by norm_num) hr (kappa_two t2)
      (by norm_num)
    have hneg : 0 < Real.log (1 + (1 - 2 * val y) / val y) :=
      Real.log_pos (by linarith only [t2])
    rw [logit_lo y0 h1, abs_neg, abs_of_pos hneg]
    exact this

end Mathri.Special.Logistic
