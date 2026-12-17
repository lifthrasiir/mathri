/-
The ends of the binary32 `exp10m1`: below `0x1.344136p5` the result stays below `2^128(1 - 2^-21)`,
from it on at least `2^128`; below `-8` it lies in the cell `(1 - 2^-25, 1)` of the 25-bit grid,
negative.
-/
module

public import Mathri.Exp10m1.F32.Red
public import Mathri.F32.Cell
import Mathri.F32.Grid
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10m1

open FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem lam_bounds :
    (ln10Lo : ℝ) / Mathri.Real.ln2Hi ≤ lam ∧ lam ≤ (ln10Hi : ℝ) / Mathri.Real.ln2Lo := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨m1, m2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have hm0 : (0 : ℝ) ≤ ln10Lo := by unfold ln10Lo; positivity
  unfold lam
  exact ⟨div_le_div₀ (by linarith only [m1, hm0]) m1 Mathri.Real.log2_pos l2,
    div_le_div₀ (by linarith only [m1, m2, hm0]) m2 hl0 l1⟩

private theorem lam_pos : 0 < lam := by
  unfold lam; exact div_pos (by linarith [ln10_gt]) Mathri.Real.log2_pos

/-- Below the overflow threshold, `10^x - 1 ≤ 2^128(1 - 2^-21)`. -/
theorem x1_below {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < 10100891 / 262144) :
    (10 : ℝ) ^ F32.val x - 1 ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  set X := F32.val x with hXd
  have hX : X ≤ 10100890 / 262144 := by
    rcases lt_or_ge |X| (2 ^ (5 : ℤ)) with h5 | h5
    · have := (abs_lt.1 h5).2; norm_num at this; linarith only [this]
    · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 5 h5
      rw [show (5 : ℤ) - 23 = -18 by norm_num, ← hXd] at hn
      have h18 : (2 : ℝ) ^ (-18 : ℤ) = 1 / 262144 := by norm_num
      rw [hn, h18] at h ⊢
      have : (n : ℝ) < 10100891 := by linarith only [h]
      have : n ≤ 10100890 := by
        have : n < 10100891 := by exact_mod_cast this
        omega
      have : (n : ℝ) ≤ 10100890 := by exact_mod_cast this
      linarith only [this]
  have hL := lam_bounds.2
  have hXL : X * lam ≤ 128 - 1 / 2 ^ 18 := by
    have h1 : (ln10Hi : ℝ) / Mathri.Real.ln2Lo * (10100890 / 262144) ≤ 128 - 1 / 2 ^ 18 := by
      unfold ln10Hi Mathri.Real.ln2Lo l10N l54N Mathri.Real.ln2N256; norm_num
    rcases le_or_gt 0 X with h0 | h0
    · have := mul_le_mul hX hL lam_pos.le (by norm_num)
      linarith only [h1, this]
    · have : X * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le lam_pos.le
      linarith only [this]
  rw [rpow10_eq_two, Mathri.Real.two_rpow_eq]
  have e : X * lam * Real.log 2 = 128 * Real.log 2 + (X * lam - 128) * Real.log 2 := by ring
  rw [e, Real.exp_add]
  have h128 : Real.exp (128 * Real.log 2) = 2 ^ 128 := by
    rw [← Mathri.Real.two_rpow_eq]; norm_num
  rw [h128]
  have hL0 := Mathri.Real.log2_pos
  have hl : 69 / 100 ≤ Real.log 2 := by
    obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
    have : (69 / 100 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [l1, this]
  -- e^(-t) ≤ 1/(1 + t) ≤ 1 - 2^-21 for t ≥ 0.69·2^-18
  set t := (128 - X * lam) * Real.log 2 with htd
  have ht : 69 / 100 / 2 ^ 18 ≤ t := by
    have : 1 / 2 ^ 18 ≤ 128 - X * lam := by linarith only [hXL]
    have := mul_le_mul this hl (by norm_num) (by linarith only [this])
    rw [htd]; linarith only [this]
  have e2 : (X * lam - 128) * Real.log 2 = -t := by rw [htd]; ring
  rw [e2]
  have h1 := Real.add_one_le_exp t
  have hp := Real.exp_pos (-t)
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (-t) * (t + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hp.le; linarith only [h2, this]
  have h3 : Real.exp (-t) ≤ 1 - 1 / 2 ^ 21 := by
    by_contra hc
    push Not at hc
    have h5 : (1 - 1 / 2 ^ 21) * (t + 1) < Real.exp (-t) * (t + 1) :=
      mul_lt_mul_of_pos_right hc (by linarith only [ht])
    have h6 : 1 ≤ (1 - 1 / 2 ^ 21) * (t + 1) := by nlinarith
    linarith only [h4, h5, h6]
  have h7 : (2 : ℝ) ^ 128 * Real.exp (-t) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith only [h7]

/-- From the overflow threshold on, `10^x - 1 ≥ 2^128`. -/
theorem x1_above {x : Binary32} (h : 10100891 / 262144 ≤ F32.val x) :
    2 ^ 128 ≤ (10 : ℝ) ^ F32.val x - 1 := by
  set X := F32.val x
  have hL := lam_bounds.1
  have hXL : 128 + 1 / 2 ^ 20 ≤ X * lam := by
    have h1 : 128 + 1 / 2 ^ 20 ≤ (10100891 / 262144) * ((ln10Lo : ℝ) / Mathri.Real.ln2Hi) := by
      unfold ln10Lo Mathri.Real.ln2Hi l10N l54N Mathri.Real.ln2N256; norm_num
    have h0 : (0 : ℝ) ≤ (ln10Lo : ℝ) / Mathri.Real.ln2Hi :=
      div_nonneg (by unfold ln10Lo; positivity) (by unfold Mathri.Real.ln2Hi; norm_num)
    have := mul_le_mul h hL h0 (by linarith only [h])
    linarith only [h1, this]
  rw [rpow10_eq_two, Mathri.Real.two_rpow_eq]
  have e : X * lam * Real.log 2 = 128 * Real.log 2 + (X * lam - 128) * Real.log 2 := by ring
  rw [e, Real.exp_add]
  have h128 : Real.exp (128 * Real.log 2) = 2 ^ 128 := by
    rw [← Mathri.Real.two_rpow_eq]; norm_num
  rw [h128]
  have hl : 69 / 100 ≤ Real.log 2 := by
    obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
    have : (69 / 100 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [l1, this]
  have ht : 69 / 100 / 2 ^ 20 ≤ (X * lam - 128) * Real.log 2 := by
    have : 1 / 2 ^ 20 ≤ X * lam - 128 := by linarith only [hXL]
    have := mul_le_mul this hl (by norm_num) (by linarith only [this])
    linarith only [this]
  have h1 := Real.add_one_le_exp ((X * lam - 128) * Real.log 2)
  have h2 : (2 : ℝ) ^ 128 * (1 + 69 / 100 / 2 ^ 20) ≤
      2 ^ 128 * Real.exp ((X * lam - 128) * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [ht, h1]) (by positivity)
  have : (2 : ℝ) ^ 128 + 1 ≤ 2 ^ 128 * (1 + 69 / 100 / 2 ^ 20) := by norm_num
  linarith only [h2]

/-- The cell of the 25-bit grid just below `1`. -/
def nM1 : ℕ := 127 * 2 ^ 24 - 1

theorem g25_nM1 : F32.g25 nM1 = 1 - 1 / 2 ^ 25 ∧ F32.g25 (nM1 + 1) = 1 := by
  unfold F32.g25 nM1
  constructor <;> norm_num

/-- Below `-8`, `10^x - 1` is negative, and its magnitude lies in `(1 - 2^-25, 1)`. -/
theorem x1_below8 {X : ℝ} (h : X < -8) :
    (10 : ℝ) ^ X - 1 < 0 ∧ 1 - 1 / 2 ^ 25 < |(10 : ℝ) ^ X - 1| ∧ |(10 : ℝ) ^ X - 1| < 1 := by
  have h0 : 0 < (10 : ℝ) ^ X := Real.rpow_pos_of_pos (by norm_num) X
  have h1 : (10 : ℝ) ^ X < (10 : ℝ) ^ (-8 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  have h8 : (10 : ℝ) ^ (-8 : ℝ) = 1 / 10 ^ 8 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h8] at h1
  have hneg : (10 : ℝ) ^ X - 1 < 0 := by
    have : (1 : ℝ) / 10 ^ 8 < 1 := by norm_num
    linarith only [h1]
  refine ⟨hneg, ?_, ?_⟩ <;> rw [abs_of_neg hneg]
  · have : (1 : ℝ) / 10 ^ 8 < 1 / 2 ^ 25 := by norm_num
    linarith only [h1]
  · linarith only [h0]

end Mathri.Exp10m1
