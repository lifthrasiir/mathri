/-
The root for two small parameters by the logistic of `S = I/b - (1-I)/a` (`root_or`): `log(x/(1-x))` is `S` nearly, unless the root is below
`2^-1100` or that close to 1, and `|S| ≥ 760`; and `x = 1/(1 + e^-T)` nearly for `T` near the logarithm (`logistic_near`).
-/
module

public import Mathri.Special.BetaincInv.TinyR
import Mathri.Special.BetaincReg.Loss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Numerics Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {a b x T : ℝ}

/-- `I/b - (1-I)/a`. -/
noncomputable def sT (a b x : ℝ) : ℝ := betainc a b x / b - (1 - betainc a b x) / a

private theorem sT_mono (ha : 0 < a) (hb : 0 < b) {x0 : ℝ} (h0 : 0 < x) (hx : x ≤ x0) (h1 : x0 < 1) : sT a b x ≤ sT a b x0 := by
  have m := inc_mono ha hb h0 hx h1
  have h1 := div_le_div_of_nonneg_right m hb.le
  have h2 := div_le_div_of_nonneg_right (by linarith only [m] : 1 - betainc a b x0 ≤ 1 - betainc a b x) ha.le
  unfold sT
  linarith only [h1, h2]

private theorem lgt_lo : lgt (1 / 2 ^ 1100) ≤ -761 := by
  unfold lgt
  have h1 : Real.log (1 / 2 ^ 1100) = -(1100 * Real.log 2) := by rw [one_div, Real.log_inv, Real.log_pow]; norm_num
  have h2 : -1 ≤ Real.log (1 - 1 / 2 ^ 1100) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_neg_one_lt_d9
    exact this.le.trans (by norm_num)
  have := Real.log_two_gt_d9
  rw [h1]; linarith only [h2, this]

/-- Of both signs: `lgt (1 - x) = -lgt x`. -/
theorem lgt_co : lgt (1 - x) = -lgt x := by unfold lgt; rw [sub_sub_cancel]; ring

/-- **The root by `S`.** -/
theorem root_or (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1 / 2 ^ 100) (hb1 : b ≤ 1 / 2 ^ 100) (x0 : 0 < x) (x1 : x < 1) :
    |lgt x - sT a b x| ≤ 1 / 2 ^ 77 ∧ |lgt x| ≤ 770 ∨ x < 1 / 2 ^ 1100 ∧ sT a b x ≤ -760 ∨ 1 - x < 1 / 2 ^ 1100 ∧ 760 ≤ sT a b x := by
  have p : (0 : ℝ) < 1 / 2 ^ 1100 := by positivity
  have p1 : (1 : ℝ) / 2 ^ 1100 ≤ 1 / 4 := by norm_num
  have t : (1 : ℝ) / 2 ^ 77 ≤ 1 := by norm_num
  by_cases c : x < 1 / 2 ^ 1100
  · right; left
    refine ⟨c, ?_⟩
    have h := logit_near (x := 1 / 2 ^ 1100) ha hb ha1 hb1 le_rfl (by linarith only [p1])
    have m := sT_mono ha hb x0 c.le (by linarith only [p1])
    have := lgt_lo
    have h := (abs_le.1 h).1
    unfold sT at m ⊢
    linarith only [m, h, this, t]
  by_cases d : 1 - x < 1 / 2 ^ 1100
  · right; right
    refine ⟨d, ?_⟩
    have h := logit_near (x := 1 - 1 / 2 ^ 1100) ha hb ha1 hb1 (by linarith only [p1]) (by linarith only [p1])
    have m := sT_mono (x0 := x) (x := 1 - 1 / 2 ^ 1100) ha hb (by linarith only [p1]) (by linarith only [d]) x1
    have := lgt_lo
    rw [lgt_co] at h
    have h := (abs_le.1 h).2
    unfold sT at m ⊢
    linarith only [m, h, this, t]
  · left
    have c := not_lt.1 c
    have d := not_lt.1 d
    refine ⟨logit_near ha hb ha1 hb1 c d, ?_⟩
    have lg : ∀ {z : ℝ}, 1 / 2 ^ 1100 ≤ z → z < 1 → 0 ≤ -Real.log z ∧ -Real.log z ≤ 770 := fun {z} h h' => by
      have z0 := lt_of_lt_of_le p h
      have k := Real.log_le_log p h
      rw [one_div, Real.log_inv, Real.log_pow] at k
      have := Real.log_two_lt_d9
      push_cast at k
      have n := Real.log_nonpos z0.le h'.le
      constructor <;> linarith only [k, this, n]
    obtain ⟨l0, l1⟩ := lg c x1
    obtain ⟨m0, m1⟩ := lg d (by linarith only [x0])
    unfold lgt
    rw [abs_le]; constructor <;> linarith only [l0, l1, m0, m1]

/-- `x` by its logarithm. -/
theorem x_lgt (x0 : 0 < x) (x1 : x < 1) : x = 1 / (1 + Real.exp (-lgt x)) := by
  have y0 : 0 < 1 - x := by linarith only [x1]
  unfold lgt
  rw [neg_sub, Real.exp_sub, Real.exp_log x0, Real.exp_log y0]
  field_simp
  ring

/-- **The logistic function** near the logarithm of the root. -/
theorem logistic_near (x0 : 0 < x) (x1 : x < 1) {δ : ℝ} (h : |lgt x - T| ≤ δ) (hδ : δ ≤ 1 / 2) : |1 / (1 + Real.exp (-T)) - x| ≤ 2 * δ * x := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans h
  have q := Real.abs_exp_sub_one_le (x := -(lgt x - T)) (by rw [abs_neg]; exact h.trans (by linarith only [hδ]))
  rw [abs_neg] at q
  have r : Real.exp (-lgt x) = Real.exp (-T) * Real.exp (-(lgt x - T)) := by rw [← Real.exp_add]; congr 1; ring
  have X := x_lgt x0 x1
  have e := Real.exp_pos (-T)
  have k := Real.exp_pos (-(lgt x - T))
  rw [r] at X
  generalize Real.exp (-T) = u at *
  generalize Real.exp (-(lgt x - T)) = w at *
  have E : 1 / (1 + u) - x = x * (u * (w - 1) / (1 + u)) := by
    rw [X]
    have : 0 < 1 + u * w := by positivity
    field_simp
    ring
  rw [E, abs_mul, abs_of_pos x0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ x0.le
  rw [abs_div, abs_mul, abs_of_pos e, abs_of_pos (by positivity : 0 < 1 + u), div_le_iff₀ (by positivity)]
  have m := mul_le_mul_of_nonneg_left (q.trans (by linarith only [h] : 2 * |lgt x - T| ≤ 2 * δ)) e.le
  linarith only [m, δ0]

end Mathri.Special.BetaincInv
