/-
What `cexpf` and `cexp` share: the parts of `e^(x+iy)`, the product of a correctly rounded `e^x`,
subnormal or 0 included, and a value of relative error `2^-53`, and the sign of such a value.
-/
module

public import Mathri.Complex.Exp.Spec
public import Mathri.Complex.Sinh.Rel
public import Mathri.Complex.Sinh.Special
public import Mathri.Exp.Spec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Exp

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)

theorem cexp_parts (x y : ℝ) :
    (Complex.exp ⟨x, y⟩).re = Real.exp x * Real.cos y ∧
      (Complex.exp ⟨x, y⟩).im = Real.exp x * Real.sin y :=
  ⟨Complex.exp_re _, Complex.exp_im _⟩

/-- The least subnormal, `2^-1074`. -/
noncomputable abbrev dd : ℝ := 2 ^ (-1074 : ℤ)

/-- A correctly rounded `e^x`, subnormal results and 0 included. -/
theorem exp_err {f : Binary64 → Binary64} (h : Mathri.Exp.ExpSpec64CR f) {x : Binary64}
    (hx : Fin64 x) (hl : val x ≤ 709) :
    Fin64 (f x) ∧ |val (f x) - Real.exp (val x)| ≤ uu * Real.exp (val x) + dd := by
  have h1 := h.1 x hx (by linarith only [hl, Real.log_two_gt_d9])
  refine ⟨h1.1, ?_⟩
  have := rn_abs_err h1
  rwa [abs_of_pos (Real.exp_pos _)] at this

/-- As `exp_err`, where the result is normal. -/
theorem exp_rel {f : Binary64 → Binary64} (h : Mathri.Exp.ExpSpec64CR f) {x : Binary64}
    (hx : Fin64 x) (hl : |val x| ≤ 700) : Rel (f x) (Real.exp (val x)) uu := by
  obtain ⟨h1, h2⟩ := abs_le.1 hl
  refine .of_rn (h.1 x hx (by linarith only [h2, Real.log_two_gt_d9])) (.inr ?_)
  rw [abs_of_pos (Real.exp_pos _), show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg,
    zpow_natCast]
  have := exp_le_two_pow 1022 (a := -val x) (by norm_num; linarith only [h1])
  rw [Real.exp_neg] at this
  exact inv_le_of_inv_le₀ (Real.exp_pos _) this

private theorem prod_real {a g X G d : ℝ} (hX : 0 ≤ X) (hd : 0 ≤ d) (hG : |G| ≤ 1)
    (ha : |a - X| ≤ uu * X + d) (hg : |g - G| ≤ uu * |G|) :
    |a * g - X * G| ≤ (2 * uu + uu * uu) * |X * G| + 2 * d := by
  have hu : 0 ≤ uu := by positivity
  have hu1 : uu ≤ 1 := by rw [uu_eq]; norm_num
  have hg1 : |g| ≤ (1 + uu) * |G| := by
    have := abs_sub_abs_le_abs_sub g G
    linarith only [this, hg]
  have hG0 := abs_nonneg G
  have e : a * g - X * G = (a - X) * g + X * (g - G) := by ring
  have h1 : |(a - X) * g| ≤ (uu * X + d) * ((1 + uu) * |G|) := by
    rw [abs_mul]; exact mul_le_mul ha hg1 (abs_nonneg _) (by positivity)
  have h2 : |X * (g - G)| ≤ X * (uu * |G|) := by
    rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hg hX
  have h3 : d * ((1 + uu) * |G|) ≤ d * 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hd
    calc (1 + uu) * |G| ≤ 2 * 1 := mul_le_mul (by linarith only [hu1]) hG hG0 (by norm_num)
      _ = 2 := by norm_num
  rw [e, abs_mul X G, abs_of_nonneg hX]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, h3]

/-- The product of a rounded exponential (`X = e^x`) and a rounded sine or cosine `G`. -/
theorem prod_err {a g : Binary64} {X G : ℝ} (fa : Fin64 a) (fg : Fin64 g) (hX : 0 ≤ X)
    (hX1 : X ≤ 2 ^ 1022) (hG : |G| ≤ 1) (ha : |val a - X| ≤ uu * X + dd)
    (hg : |val g - G| ≤ uu * |G|) :
    Fin64 (a * g) ∧ |val (a * g) - X * G| ≤ 7 / 2 * uu * |X * G| + 4 * dd := by
  have hd : 0 ≤ dd := by positivity
  have hd1 : dd ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h := prod_real hX hd hG ha hg
  have hXG : |X * G| ≤ X := by
    rw [abs_mul, abs_of_nonneg hX]; exact mul_le_of_le_one_right hX hG
  have h2 := abs_sub_abs_le_abs_sub (val a * val g) (X * G)
  have hP := abs_nonneg (X * G)
  rw [uu_eq] at h ⊢
  have hm : |val a * val g| ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1022 : ℕ) : ℤ) + 1 by norm_num, zpow_add₀ (by norm_num), zpow_natCast,
      zpow_one]
    have h1022 : (8 : ℝ) ≤ 2 ^ 1022 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ 1022 = M at hX1 h1022 ⊢
    linarith only [h, h2, hXG, hX1, h1022, hd1, hP]
  have fm := F64.mul_fin fa fg hm
  refine ⟨fm, ?_⟩
  have h3 := rn_abs_err ⟨fm, F64.mul_val fm⟩
  have h3' : |val (a * g) - val a * val g| ≤ 1 / 9007199254740992 * |val a * val g| + dd := by
    rw [← uu_eq]; exact h3
  have h4 := abs_sub_le (val (a * g)) (val a * val g) (X * G)
  linarith only [h, h2, h3', h4, hP, hd]

/-- A value of relative error below 1 has the sign of the exact one. -/
theorem rel_neg_iff {w : Binary64} {v : ℝ} (h : Rel w v uu) : val w < 0 ↔ v < 0 := by
  have h2 := h.2
  rw [uu_eq] at h2
  rcases lt_trichotomy v 0 with h0 | h0 | h0
  · rw [abs_of_neg h0] at h2
    exact iff_of_true (by linarith only [(abs_le.1 h2).2, h0]) h0
  · rw [h0, abs_zero, mul_zero, sub_zero] at h2
    rw [h0, abs_nonpos_iff.1 h2]
  · rw [abs_of_pos h0] at h2
    exact iff_of_false (by linarith only [(abs_le.1 h2).1, h0]) (not_lt.2 h0.le)

end Mathri.Complex.Exp
