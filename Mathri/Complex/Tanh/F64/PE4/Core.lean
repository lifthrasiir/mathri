/-
The error analysis of `mathri_ctanh_pe4`: the two numerators `sinh x · cosh x` and `sin y · cos y`,
the denominator `sinh² x + cos² y` and their quotients in binary64, from the correctly rounded
functions.

Below `2^-30` a numerator is the argument itself, so that no step but the last can underflow. The
last does so harmlessly, with half a least subnormal of absolute error.
-/
module

public import Mathri.Complex.Tanh.Range
public import Mathri.Complex.Tanh.Real
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
public import Mathri.Sinh.Spec
import Mathri.Complex.Tanh.Lower
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Tanh.F64.PE4

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

set_option exponentiation.threshold 1020

/-! ## Real facts -/

/-- `sinh x · cosh x` is `x` within `x²`, relatively. -/
theorem sinh_cosh_tiny (x : ℝ) :
    |x - Real.sinh x * Real.cosh x| ≤ x ^ 2 * |Real.sinh x * Real.cosh x| := by
  wlog hx : 0 ≤ x with H
  · have := H (-x) (by linarith only [hx])
    rw [Real.sinh_neg, Real.cosh_neg, neg_mul, abs_neg, neg_sq,
      show -x - -(Real.sinh x * Real.cosh x) = -(x - Real.sinh x * Real.cosh x) by ring,
      abs_neg] at this
    exact this
  have hs := Real.self_le_sinh_iff.2 hx
  have hc := Real.one_le_cosh x
  have hs0 : 0 ≤ Real.sinh x := hx.trans hs
  have hsc : Real.sinh x ≤ x * Real.cosh x := by
    rcases hx.eq_or_lt with rfl | hp
    · simp
    · obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope Real.sinh hp Real.continuous_sinh.continuousOn
        Real.differentiable_sinh.differentiableOn
      rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hp.ne'] at e
      rw [← e, mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) hx
      rw [abs_of_pos ht.1, abs_of_pos hp]; exact ht.2.le
  have hP : 0 ≤ Real.sinh x * Real.cosh x := by positivity
  have h1 : x ≤ Real.sinh x * Real.cosh x := hs.trans (le_mul_of_one_le_right hs0 hc)
  rw [abs_of_nonneg hP, abs_of_nonpos (by linarith only [h1])]
  have e := Real.cosh_sq x
  -- `sinh ≤ x cosh`, so `sinh cosh - x ≤ sinh cosh - sinh / cosh = sinh³ / cosh`
  have h2 : Real.sinh x * Real.cosh x ≤ x * Real.cosh x ^ 2 := by
    rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hsc (by linarith only [hc])
  have h3 : x * Real.sinh x ^ 2 ≤ x * (x * (Real.sinh x * Real.cosh x)) := by
    refine mul_le_mul_of_nonneg_left ?_ hx
    have := mul_le_mul_of_nonneg_left hsc hs0
    linarith only [this]
  rw [e] at h2
  linarith only [h2, h3]

/-- `sin y · cos y` is `y` within `2 y²`, relatively. -/
theorem sin_cos_tiny {y : ℝ} (h : |y| ≤ 1 / 2) :
    |y - Real.sin y * Real.cos y| ≤ 2 * y ^ 2 * |Real.sin y * Real.cos y| := by
  wlog hy : 0 ≤ y with H
  · have := H (y := -y) (by rwa [abs_neg]) (by linarith only [hy])
    rw [Real.sin_neg, Real.cos_neg, neg_mul, abs_neg, neg_sq,
      show -y - -(Real.sin y * Real.cos y) = -(y - Real.sin y * Real.cos y) by ring,
      abs_neg] at this
    exact this
  rw [abs_of_nonneg hy] at h
  rcases hy.eq_or_lt with rfl | hp
  · simp
  have hpi := Real.pi_gt_three
  have hs := (Real.sin_lt hp).le
  have hc : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hp, hpi], by linarith only [h, hpi]⟩
  have hc1 := Real.cos_le_one y
  have hs0 := (Real.sin_pos_of_pos_of_lt_pi hp (by linarith only [h, hpi])).le
  have ht : y * Real.cos y ≤ Real.sin y := by
    have := (Real.lt_tan hp (by linarith only [h, hpi])).le
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this
  have hP : 0 ≤ Real.sin y * Real.cos y := mul_nonneg hs0 hc.le
  have h1 : Real.sin y * Real.cos y ≤ y := (mul_le_of_le_one_right hs0 hc1).trans hs
  rw [abs_of_nonneg hP, abs_of_nonneg (by linarith only [h1])]
  have e := Real.sin_sq_add_cos_sq y
  have hsq : Real.sin y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith only [h, hy]
  -- `y cos² ≤ sin cos` and `cos² ≥ 1 - y²`
  have h2 : y * Real.cos y ^ 2 ≤ Real.sin y * Real.cos y := by
    rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ht hc.le
  have h3 : y * (1 - y ^ 2) ≤ Real.sin y * Real.cos y :=
    (mul_le_mul_of_nonneg_left (by linarith only [e, hsq]) hy).trans h2
  have h4 : y ≤ 2 * (Real.sin y * Real.cos y) := by
    have := mul_le_mul_of_nonneg_left hy2 hy
    linarith only [this, h3, hy]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg y)
  linarith only [h3, h5]

private theorem exp_nat (n : ℕ) : Real.exp n = Real.exp 1 ^ n := by
  rw [← Real.exp_nat_mul, mul_one]

theorem sinh_350 {x : ℝ} (h : 350 ≤ x) : (2 : ℝ) ^ (500 : ℤ) ≤ Real.sinh x := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 350 ≤ Real.exp (350 : ℕ) := by
    rw [exp_nat]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) _
  have h3 := Real.exp_le_exp.2 (show ((350 : ℕ) : ℝ) ≤ x by push_cast; exact h)
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  have h5 : (2 : ℝ) ^ (500 : ℤ) * 2 + 1 ≤ 2.7 ^ 350 := by norm_num
  rw [Real.sinh_eq]
  have h6 := (h5.trans h2).trans h3
  generalize (2 : ℝ) ^ (500 : ℤ) = q at *
  linarith only [h4, h6]

theorem sinh_700 {x : ℝ} (h : 700 ≤ x) : (2 : ℝ) ^ (1000 : ℤ) ≤ Real.sinh x := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 700 ≤ Real.exp (700 : ℕ) := by
    rw [exp_nat]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) _
  have h3 := Real.exp_le_exp.2 (show ((700 : ℕ) : ℝ) ≤ x by push_cast; exact h)
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  have h5 : (2 : ℝ) ^ (1000 : ℤ) * 2 + 1 ≤ 2.7 ^ 700 := by norm_num
  rw [Real.sinh_eq]
  have h6 := (h5.trans h2).trans h3
  generalize (2 : ℝ) ^ (1000 : ℤ) = q at *
  linarith only [h4, h6]

private theorem cosh_350 {x : ℝ} (h : |x| ≤ 350) : Real.cosh x ≤ 2 ^ (505 : ℤ) := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (350 : ℕ) ≤ (2.7183 : ℝ) ^ 350 := by
    rw [exp_nat]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) _
  have h3 := Real.exp_le_exp.2 (show x ≤ (350 : ℕ) by push_cast; exact (le_abs_self x).trans h)
  have h4 := Real.exp_le_exp.2 (show -x ≤ (350 : ℕ) by push_cast; exact (neg_le_abs x).trans h)
  have h5 : (2.7183 : ℝ) ^ 350 ≤ 2 ^ (505 : ℤ) := by norm_num
  rw [Real.cosh_eq]
  have h6 := h2.trans h5
  have h7 := h3.trans h6
  have h8 := h4.trans h6
  generalize (2 : ℝ) ^ (505 : ℤ) = q at *
  linarith only [h7, h8]

private theorem cosh_700 {x : ℝ} (h : |x| ≤ 700) : Real.cosh x ≤ 2 ^ (1011 : ℤ) := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (700 : ℕ) ≤ (2.7183 : ℝ) ^ 700 := by
    rw [exp_nat]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) _
  have h3 := Real.exp_le_exp.2 (show x ≤ (700 : ℕ) by push_cast; exact (le_abs_self x).trans h)
  have h4 := Real.exp_le_exp.2 (show -x ≤ (700 : ℕ) by push_cast; exact (neg_le_abs x).trans h)
  have h5 : (2.7183 : ℝ) ^ 700 ≤ 2 ^ (1011 : ℤ) := by norm_num
  rw [Real.cosh_eq]
  have h6 := h2.trans h5
  have h7 := h3.trans h6
  have h8 := h4.trans h6
  generalize (2 : ℝ) ^ (1011 : ℤ) = q at *
  linarith only [h7, h8]

theorem abs_sinh_le (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have h := Real.cosh_sq x
  exact abs_le_of_sq_le_sq (by linarith only [h]) (Real.cosh_pos x).le

private theorem abs_le_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg x)

/-! ## The terms -/

/-- `|x|`, up to the sign of a zero. -/
def aF (x : Binary64) : Binary64 :=
  if decide (x < (d64 0 : Binary64)) = true then -x else x

/-- `sinh x · cosh x`, `sin y · cos y` and the denominator. -/
def n1F (sh ch : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if decide (aF x < d64 0x3e10000000000000) = true then x else sh x * ch x
def n2F (s c : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  if decide (aF y < d64 0x3e10000000000000) = true then y else s y * c y
def dF (sh c : Binary64 → Binary64) (x y : Binary64) : Binary64 := sh x * sh x + c y * c y

theorem zero_spec : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem m30_spec : Fin64 (d64 0x3e10000000000000) ∧
    val (d64 0x3e10000000000000) = 2 ^ (-30 : ℤ) := by
  have := F64.of_decodes (w := 0x3e10000000000000) (q := 1 / 2 ^ 30) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

theorem aF_spec {x : Binary64} (hx : Fin64 x) : Fin64 (aF x) ∧ val (aF x) = |val x| := by
  unfold aF
  by_cases h : val x < 0
  · rw [ite_eq_left (decide_eq_true ((F64.lt_iff hx zero_spec.1).2 (by rwa [zero_spec.2])))]
    exact ⟨F64.neg_fin hx, by rw [F64.val_neg hx, abs_of_neg h]⟩
  · rw [ite_eq_right (fun h' => h (by
      have := (F64.lt_iff hx zero_spec.1).1 (of_decide_eq_true h'); rwa [zero_spec.2] at this))]
    exact ⟨hx, (abs_of_nonneg (not_lt.1 h)).symm⟩

theorem aF_lt {x : Binary64} (hx : Fin64 x) {w : ℕ} {r : ℝ} (hw : Fin64 (d64 w) ∧ val (d64 w) = r) :
    decide (aF x < d64 w) = true ↔ |val x| < r := by
  rw [decide_eq_true_iff, F64.lt_iff (aF_spec hx).1 hw.1, (aF_spec hx).2, hw.2]

section
variable {s c sh ch : Binary64 → Binary64} {x y : Binary64}

private theorem lt1024 {v : ℝ} (h : v ≤ 2 ^ (1011 : ℤ)) : v < 2 ^ 1024 :=
  h.trans_lt (by rw [← zpow_natCast]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

private theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem cos_ok (hc : Cos.CosSpec64CR c) (hy : Fin64 y) :
    Rel (c y) (Real.cos (val y)) (2 ^ (-53 : ℤ)) ∧ Mag 61 0 (Real.cos (val y)) := by
  have hm : Mag 61 0 (Real.cos (val y)) :=
    ⟨le_of_eq_of_le (by norm_num) (cos_lower hy), by simpa using Real.abs_cos_le_one _⟩
  exact ⟨.of_rn (hc.1 _ hy) (.inr (le_trans (p_le (by norm_num)) hm.1)), hm⟩

/-- `sin y · cos y`. -/
theorem n2_ok (hs : Sin.SinSpec64CR s) (hc : Cos.CosSpec64CR c) (hy : Fin64 y) :
    Rel (n2F s c y) (Real.sin (val y) * Real.cos (val y)) (31 / 10 * 2 ^ (-53 : ℤ)) := by
  unfold n2F
  by_cases h : |val y| < 2 ^ (-30 : ℤ)
  · rw [ite_eq_left ((aF_lt hy m30_spec).2 h)]
    refine ⟨hy, (sin_cos_tiny (h.le.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
    have := pow_le_pow_left₀ (abs_nonneg _) h.le 2
    rw [sq_abs] at this
    exact (mul_le_mul_of_nonneg_left this zero_le_two).trans (by norm_num)
  · rw [ite_eq_right (fun h' => h ((aF_lt hy m30_spec).1 h'))]
    have hsm : Mag 61 0 (Real.sin (val y)) := by
      refine ⟨?_, by simpa using Real.abs_sin_le_one _⟩
      rcases sin_lower hy with h1 | ⟨h1, -⟩
      · exact le_trans (by norm_num) h1
      · refine le_trans ?_ h1
        have h2 := not_lt.1 h
        have h3 : (2 : ℝ) ^ (-61 : ℤ) ≤ 2 ^ (-30 : ℤ) / 2 := by norm_num
        exact h3.trans (div_le_div_of_nonneg_right h2 (by norm_num))
    obtain ⟨r2, hcm⟩ := cos_ok hc hy
    exact (Rel.of_rn (hs.1 _ hy) (.inr (le_trans (p_le (by norm_num)) hsm.1))).mul r2
      (by positivity) (by norm_num) (.inr ((hsm.mul hcm).nml (by norm_num) (by norm_num)))
      (by norm_num)

private theorem sinh_rn (hsh : Sinh.SinhSpec64CR sh) (hx : Fin64 x) (h : |val x| ≤ 700) :
    Fin64 (sh x) ∧ val (sh x) = Formats.BinaryInterchange.Model.roundAt F64.fmt
      (Real.sinh (val x)) :=
  hsh.1 _ hx (lt1024 ((abs_sinh_le _).trans (cosh_700 h)))

/-- `sinh x · cosh x`. -/
theorem n1_ok (hsh : Sinh.SinhSpec64CR sh) (hch : Sinh.CoshSpec64CR ch) (hx : Fin64 x)
    (hb : |val x| ≤ 350) :
    Rel (n1F sh ch x) (Real.sinh (val x) * Real.cosh (val x)) (31 / 10 * 2 ^ (-53 : ℤ)) := by
  unfold n1F
  by_cases h : |val x| < 2 ^ (-30 : ℤ)
  · rw [ite_eq_left ((aF_lt hx m30_spec).2 h)]
    refine ⟨hx, (sinh_cosh_tiny _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
    have := pow_le_pow_left₀ (abs_nonneg _) h.le 2
    rw [sq_abs] at this
    exact this.trans (by norm_num)
  · rw [ite_eq_right (fun h' => h ((aF_lt hx m30_spec).1 h'))]
    have hcb := cosh_350 hb
    have hc1 := Real.one_le_cosh (val x)
    have hcm : Mag 0 505 (Real.cosh (val x)) := by
      refine ⟨?_, ?_⟩ <;> rw [abs_of_pos (by linarith only [hc1])]
      · simp
      · exact hcb
    have hsm : Mag 30 505 (Real.sinh (val x)) :=
      ⟨(not_lt.1 h).trans (abs_le_sinh _), (abs_sinh_le _).trans hcb⟩
    have r1 := Rel.of_rn (sinh_rn hsh hx (hb.trans (by norm_num)))
      (.inr (le_trans (p_le (by norm_num)) hsm.1))
    have r2 := Rel.of_rn (hch.1 _ hx (lt1024 (hcb.trans (p_le (by norm_num)))))
      (.inr (le_trans (p_le (by norm_num)) hcm.1))
    exact r1.mul r2 (by positivity) (by norm_num)
      (.inr ((hsm.mul hcm).nml (by norm_num) (by norm_num))) (by norm_num)

/-- `sinh² x`, within an absolute error that the denominator never sees. -/
private theorem ss_ok (hsh : Sinh.SinhSpec64CR sh) (hx : Fin64 x) (hb : |val x| ≤ 350) :
    Fin64 (sh x * sh x) ∧ |val (sh x * sh x) - Real.sinh (val x) * Real.sinh (val x)| ≤
      31 / 10 * 2 ^ (-53 : ℤ) * (Real.sinh (val x) * Real.sinh (val x)) + 2 ^ (-200 : ℤ) := by
  have hr := sinh_rn hsh hx (hb.trans (by norm_num))
  by_cases h : (2 : ℝ) ^ (-300 : ℤ) ≤ |Real.sinh (val x)|
  · have hsm : Mag 300 505 (Real.sinh (val x)) := ⟨h, (abs_sinh_le _).trans (cosh_350 hb)⟩
    have r1 := Rel.of_rn hr (.inr (le_trans (p_le (by norm_num)) hsm.1))
    have r := r1.mul r1 (l := 31 / 10 * 2 ^ (-53 : ℤ)) (by positivity) (by norm_num)
      (.inr ((hsm.mul hsm).nml (by norm_num) (by norm_num))) (by norm_num)
    refine ⟨r.1, r.2.trans ?_⟩
    rw [abs_mul_self]
    exact le_add_of_nonneg_right (by positivity)
  · have h' := (not_le.1 h).le
    have hS : |val (sh x)| ≤ 2 ^ (-250 : ℤ) := by
      have h1 := rn_abs_err hr
      have h2 := abs_sub_abs_le_abs_sub (val (sh x)) (Real.sinh (val x))
      have h3 : (2 : ℝ) ^ (-53 : ℤ) * |Real.sinh (val x)| ≤ 1 * |Real.sinh (val x)| :=
        mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      have h4 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-300 : ℤ) := p_le (by norm_num)
      have h5 : (3 : ℝ) * 2 ^ (-300 : ℤ) ≤ 2 ^ (-250 : ℤ) := by
        rw [show (-250 : ℤ) = -300 + 50 by norm_num, zpow_add₀ (by norm_num), mul_comm]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      refine le_trans ?_ h5
      generalize (2 : ℝ) ^ (-300 : ℤ) = q at *
      linarith only [h1, h2, h3, h4, h']
    have hz : |val (sh x) * val (sh x)| ≤ 2 ^ (-500 : ℤ) := by
      rw [abs_mul, show (-500 : ℤ) = -250 + -250 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul hS hS (abs_nonneg _) (by positivity)
    have hv : |Real.sinh (val x) * Real.sinh (val x)| ≤ 2 ^ (-500 : ℤ) := by
      rw [abs_mul, show (-500 : ℤ) = -250 + -250 by norm_num, zpow_add₀ (by norm_num)]
      have := h'.trans (p_le (show (-300 : ℤ) ≤ -250 by norm_num))
      exact mul_le_mul this this (abs_nonneg _) (by positivity)
    have hf := F64.mul_fin hr.1 hr.1 (hz.trans (p_le (by norm_num)))
    have h1 := rn_abs_err ⟨hf, F64.mul_val hf⟩
    refine ⟨hf, ?_⟩
    have h2 := abs_sub_abs_le_abs_sub (val (sh x * sh x)) (val (sh x) * val (sh x))
    have h3 := abs_sub (val (sh x * sh x)) (Real.sinh (val x) * Real.sinh (val x))
    have h4 : (2 : ℝ) ^ (-53 : ℤ) * |val (sh x) * val (sh x)| ≤ 1 * |val (sh x) * val (sh x)| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have h5 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-500 : ℤ) := p_le (by norm_num)
    have h6 : (4 : ℝ) * 2 ^ (-500 : ℤ) ≤ 2 ^ (-200 : ℤ) := by
      rw [show (-200 : ℤ) = -500 + 300 by norm_num, zpow_add₀ (by norm_num), mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have h7 : 0 ≤ 31 / 10 * (2 : ℝ) ^ (-53 : ℤ) * (Real.sinh (val x) * Real.sinh (val x)) :=
      mul_nonneg (by positivity) (mul_self_nonneg _)
    refine le_trans ?_ (h6.trans (le_add_of_nonneg_left h7))
    generalize (2 : ℝ) ^ (-500 : ℤ) = q at *
    linarith only [h1, h2, h3, h4, h5, hz, hv]

theorem den_mag (hy : Fin64 y) (hb : |val x| ≤ 350) : Mag 122 1011 (den (val x) (val y)) := by
  have hs := (abs_sinh_le (val x)).trans (cosh_350 hb)
  have h1 : Real.sinh (val x) * Real.sinh (val x) ≤ 2 ^ (1010 : ℤ) := by
    rw [← abs_mul_abs_self, show (1010 : ℤ) = 505 + 505 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul hs hs (abs_nonneg _) (by positivity)
  have hcm : Mag 61 0 (Real.cos (val y)) :=
    ⟨le_of_eq_of_le (by norm_num) (cos_lower hy), by simpa using Real.abs_cos_le_one _⟩
  have e : den (val x) (val y) = Real.sinh (val x) * Real.sinh (val x) +
      Real.cos (val y) * Real.cos (val y) := by unfold den; ring
  rw [e]
  exact (Mag.add (m := 122) (n := 1010) (mul_self_nonneg _) h1 (mul_self_nonneg _)
    ((hcm.mul hcm).mono (by norm_num) (by norm_num))).mono le_rfl (by norm_num)

/-- The denominator. -/
theorem d_ok (hsh : Sinh.SinhSpec64CR sh) (hc : Cos.CosSpec64CR c) (hx : Fin64 x) (hy : Fin64 y)
    (hb : |val x| ≤ 350) :
    Rel (dF sh c x y) (den (val x) (val y)) (42 / 10 * 2 ^ (-53 : ℤ)) := by
  obtain ⟨f1, e1⟩ := ss_ok hsh hx hb
  obtain ⟨rc, hcm⟩ := cos_ok hc hy
  have r2 := rc.mul rc (l := 31 / 10 * 2 ^ (-53 : ℤ)) (by positivity) (by norm_num)
    (.inr ((hcm.mul hcm).nml (by norm_num) (by norm_num))) (by norm_num)
  have hD := den_mag (x := x) hy hb
  have e : den (val x) (val y) = Real.sinh (val x) * Real.sinh (val x) +
      Real.cos (val y) * Real.cos (val y) := by unfold den; ring
  have hss := mul_self_nonneg (Real.sinh (val x))
  have hcc := mul_self_nonneg (Real.cos (val y))
  have hD0 : 0 ≤ den (val x) (val y) := by rw [e]; exact add_nonneg hss hcc
  have hz : |val (sh x * sh x) + val (c y * c y) - den (val x) (val y)| ≤
      315 / 100 * 2 ^ (-53 : ℤ) * |den (val x) (val y)| := by
    have h1 := r2.2
    rw [abs_of_nonneg hcc] at h1
    have h2 := abs_add_le (val (sh x * sh x) - Real.sinh (val x) * Real.sinh (val x))
      (val (c y * c y) - Real.cos (val y) * Real.cos (val y))
    have e2 : val (sh x * sh x) + val (c y * c y) - den (val x) (val y) =
        val (sh x * sh x) - Real.sinh (val x) * Real.sinh (val x) +
          (val (c y * c y) - Real.cos (val y) * Real.cos (val y)) := by rw [e]; ring
    have h3 : (2 : ℝ) ^ (-200 : ℤ) ≤ 5 / 100 * 2 ^ (-53 : ℤ) * |den (val x) (val y)| :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left hD.1 (by positivity))
    rw [e2]
    refine (h2.trans (add_le_add e1 h1)).trans ?_
    rw [abs_of_nonneg hD0] at h3 ⊢
    rw [e] at h3 ⊢
    linarith only [h3]
  exact .of_op (by norm_num) hz (.inr (hD.nml (by norm_num) (by norm_num)))
    (fun h => ⟨F64.add_fin f1 r2.1 h, F64.add_val (F64.add_fin f1 r2.1 h)⟩) (by norm_num)

/-- A quotient whose value may be subnormal: a unit of `2^-53` and half a least subnormal more. -/
theorem quo_ok {A B : Binary64} {a b : ℝ} (hA : Rel A a (31 / 10 * 2 ^ (-53 : ℤ)))
    (hB : Rel B b (42 / 10 * 2 ^ (-53 : ℤ))) (hb : b ≠ 0) (hq : |a / b| ≤ 2 ^ (1000 : ℤ)) :
    F64.Close64 (A / B) (a / b) 4 := by
  obtain ⟨hB0, he⟩ := div_rel hb (by norm_num) hA.2 hB.2
  have he' : |val A / val B - a / b| ≤ 74 / 10 * 2 ^ (-53 : ℤ) * |a / b| :=
    he.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have h1 : |val A / val B| ≤ (1 + 74 / 10 * 2 ^ (-53 : ℤ)) * |a / b| := by
    have := abs_sub_abs_le_abs_sub (val A / val B) (a / b)
    linarith only [this, he']
  have hf := F64.div_fin hA.1 hB.1 hB0 (h1.trans (by
    refine (mul_le_mul (show 1 + 74 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ (1 : ℤ) by norm_num) hq
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)))
  have h2 := rn_abs_err ⟨hf, F64.div_val hB.1 hf⟩
  refine close64_of_rel (k := 85 / 10 * 2 ^ (-53 : ℤ)) (j := 1) hf (by positivity) zero_le_one ?_
    (by norm_num)
  have h3 := abs_add_le (val (A / B) - val A / val B) (val A / val B - a / b)
  rw [sub_add_sub_cancel] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
  have h5 : (2 : ℝ) ^ (-53 : ℤ) * ((1 + 74 / 10 * 2 ^ (-53 : ℤ)) * |a / b|) ≤
      11 / 10 * 2 ^ (-53 : ℤ) * |a / b| := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  zlin [h2, h3, h4, h5, he']

theorem den_pos (hy : Fin64 y) (x : ℝ) : 0 < den x (val y) := by
  have := pow_pos (abs_pos.2 (cos_ne_zero hy)) 2
  rw [sq_abs] at this
  unfold den; positivity

private theorem quo_le {a b B : ℝ} (hb : 0 < b) (h : |a| ≤ B * b) : |a / b| ≤ B := by
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h

/-- The real part up to `|x| = 350`. -/
theorem re_close (hsh : Sinh.SinhSpec64CR sh) (hch : Sinh.CoshSpec64CR ch) (hc : Cos.CosSpec64CR c)
    (hx : Fin64 x) (hy : Fin64 y) (hb : |val x| ≤ 350) :
    F64.Close64 (n1F sh ch x / dF sh c x y) (reT (val x) (val y)) 4 := by
  have hD := den_pos hy (val x)
  have hm := (den_mag (x := x) hy hb).1
  rw [abs_of_pos hD] at hm
  refine quo_ok (n1_ok hsh hch hx hb) (d_ok hsh hc hx hy hb) hD.ne' (quo_le hD ?_)
  have h1 := abs_sinh_le (val x)
  have hc0 := Real.cosh_pos (val x)
  -- `cosh² = sinh² + 1`
  have h2 : |Real.sinh (val x) * Real.cosh (val x)| ≤ Real.sinh (val x) ^ 2 + 1 := by
    rw [abs_mul, abs_of_pos hc0, ← Real.cosh_sq, pow_two]
    exact mul_le_mul_of_nonneg_right h1 hc0.le
  have h3 : Real.sinh (val x) ^ 2 ≤ den (val x) (val y) := by
    unfold den; exact le_add_of_nonneg_right (sq_nonneg _)
  have h4 : (1 : ℝ) ≤ 2 ^ (122 : ℤ) * den (val x) (val y) := by
    have := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 2 ^ (122 : ℤ) by positivity)
    rwa [← zpow_add₀ (by norm_num), show (122 : ℤ) + -122 = 0 by norm_num, zpow_zero] at this
  have h5 : (2 : ℝ) ^ (122 : ℤ) + 1 ≤ 2 ^ (1000 : ℤ) :=
    le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (123 : ℤ)) (p_le (by norm_num))
  have h6 := mul_le_mul_of_nonneg_right h5 hD.le
  generalize (2 : ℝ) ^ (1000 : ℤ) = q at *
  linarith only [h2, h3, h4, h6]

/-- The imaginary part up to `|x| = 350`. -/
theorem im_close (hs : Sin.SinSpec64CR s) (hsh : Sinh.SinhSpec64CR sh) (hc : Cos.CosSpec64CR c)
    (hx : Fin64 x) (hy : Fin64 y) (hb : |val x| ≤ 350) :
    F64.Close64 (n2F s c y / dF sh c x y) (imT (val x) (val y)) 4 := by
  have hD := den_pos hy (val x)
  have hm := (den_mag (x := x) hy hb).1
  rw [abs_of_pos hD] at hm
  refine quo_ok (n2_ok hs hc hy) (d_ok hsh hc hx hy hb) hD.ne' (quo_le hD ?_)
  have h1 : |Real.sin (val y) * Real.cos (val y)| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans (one_mul _).le
  have h4 : (1 : ℝ) ≤ 2 ^ (122 : ℤ) * den (val x) (val y) := by
    have := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 2 ^ (122 : ℤ) by positivity)
    rwa [← zpow_add₀ (by norm_num), show (122 : ℤ) + -122 = 0 by norm_num, zpow_zero] at this
  exact (h1.trans h4).trans (mul_le_mul_of_nonneg_right (p_le (by norm_num)) hD.le)

/-! ## From `|x| = 350` up -/

/-- The imaginary part up to `|x| = 700`. -/
theorem im_mid (hs : Sin.SinSpec64CR s) (hsh : Sinh.SinhSpec64CR sh) (hc : Cos.CosSpec64CR c)
    (hx : Fin64 x) (hy : Fin64 y) (h1 : 350 ≤ |val x|) (h2 : |val x| ≤ 700) :
    F64.Close64 (n2F s c y / sh x / sh x) (imT (val x) (val y)) 4 := by
  have hN := n2_ok hs hc hy
  set n := Real.sin (val y) * Real.cos (val y) with hn
  have hS : (2 : ℝ) ^ (500 : ℤ) ≤ |Real.sinh (val x)| := by
    rw [Real.abs_sinh]; exact sinh_350 h1
  have hr := sinh_rn hsh hx h2
  have rS := Rel.of_rn hr (.inr ((p_le (by norm_num)).trans hS))
  set σ := Real.sinh (val x) with hσ
  have hσ0 : σ ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hS)
  have hn1 : |n| ≤ 1 := by
    rw [hn, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans (one_mul _).le
  have hS1 : (1 : ℝ) ≤ |σ| := le_trans (by norm_num) hS
  -- the first quotient
  obtain ⟨hS0, e1⟩ := div_rel hσ0 (by norm_num) hN.2 rS.2
  have e1' : |val (n2F s c y) / val (sh x) - n / σ| ≤ 42 / 10 * 2 ^ (-53 : ℤ) * |n / σ| :=
    e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have b1 : |n / σ| ≤ 1 := by
    rw [abs_div]; exact div_le_one_of_le₀ (hn1.trans hS1) (abs_nonneg _)
  have b1' : |val (n2F s c y) / val (sh x)| ≤ (1 + 42 / 10 * 2 ^ (-53 : ℤ)) * |n / σ| := by
    have := abs_sub_abs_le_abs_sub (val (n2F s c y) / val (sh x)) (n / σ)
    linarith only [this, e1']
  have f1 := F64.div_fin hN.1 hr.1 hS0 (b1'.trans (by
    refine (mul_le_mul (show 1 + 42 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ (1 : ℤ) by norm_num) b1
      (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one]; exact p_le (by norm_num)))
  have r1 := rn_abs_err ⟨f1, F64.div_val hr.1 f1⟩
  set q := n2F s c y / sh x with hq
  have g1 : |val q - n / σ| ≤ 53 / 10 * 2 ^ (-53 : ℤ) * |n / σ| + 2 ^ (-1074 : ℤ) := by
    have h3 := abs_add_le (val q - val (n2F s c y) / val (sh x))
      (val (n2F s c y) / val (sh x) - n / σ)
    rw [sub_add_sub_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_left b1' (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
    have h5 : (2 : ℝ) ^ (-53 : ℤ) * ((1 + 42 / 10 * 2 ^ (-53 : ℤ)) * |n / σ|) ≤
        11 / 10 * 2 ^ (-53 : ℤ) * |n / σ| := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    zlin [r1, h3, h4, h5, e1']
  -- the second
  have hSv : |σ| / 2 ≤ |val (sh x)| := by
    have h3 := abs_sub_abs_le_abs_sub σ (val (sh x))
    rw [abs_sub_comm] at h3
    have h4 := rS.2.trans (mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 by norm_num) (abs_nonneg _))
    linarith only [h3, h4]
  have hSv0 : 0 < |val (sh x)| := lt_of_lt_of_le (by linarith only [hS1]) hSv
  have e2 : |val q / val (sh x) - n / σ / σ| ≤
      65 / 10 * 2 ^ (-53 : ℤ) * |n / σ / σ| + 1 / 100 * 2 ^ (-1074 : ℤ) := by
    have t1 : |val q / val (sh x) - n / σ / val (sh x)| ≤
        53 / 10 * 2 ^ (-53 : ℤ) * |n / σ / val (sh x)| + 1 / 100 * 2 ^ (-1074 : ℤ) := by
      rw [← sub_div, abs_div, abs_div (n / σ), div_le_iff₀ hSv0]
      have a1 : 53 / 10 * 2 ^ (-53 : ℤ) * (|n / σ| / |val (sh x)|) * |val (sh x)| =
          53 / 10 * 2 ^ (-53 : ℤ) * |n / σ| := by field_simp
      have a2 : (1 : ℝ) ≤ 1 / 100 * |val (sh x)| := by
        have : (200 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
        have := this.trans hS
        linarith only [this, hSv]
      have a3 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) by positivity)
      rw [add_mul, a1]
      refine g1.trans (add_le_add le_rfl ?_)
      linarith only [a3]
    obtain ⟨-, t2⟩ := div_rel (a := n / σ) (x := n / σ) (j := 0) hσ0 (by norm_num)
      (by simp) rS.2
    have t2' : |n / σ / val (sh x) - n / σ / σ| ≤ 11 / 10 * 2 ^ (-53 : ℤ) * |n / σ / σ| :=
      t2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    have t3 : |n / σ / val (sh x)| ≤ 101 / 100 * |n / σ / σ| := by
      have h3 := abs_sub_abs_le_abs_sub (n / σ / val (sh x)) (n / σ / σ)
      have h4 := mul_le_mul_of_nonneg_right
        (show 11 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 100 by norm_num) (abs_nonneg (n / σ / σ))
      linarith only [h3, h4, t2']
    have t4 := mul_le_mul_of_nonneg_left t3 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
    have t5 := abs_add_le (val q / val (sh x) - n / σ / val (sh x))
      (n / σ / val (sh x) - n / σ / σ)
    rw [sub_add_sub_cancel] at t5
    have t6 := mul_nonneg (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity) (abs_nonneg (n / σ / σ))
    zlin [t1, t2', t4, t5, t6]
  -- the value itself, against `n / σ²`
  have hD : 0 < den (val x) (val y) := den_pos hy _
  have eD : den (val x) (val y) = σ ^ 2 + Real.cos (val y) ^ 2 := rfl
  have ev : |n / σ / σ - imT (val x) (val y)| ≤ 1 / 100 * 2 ^ (-53 : ℤ) * |imT (val x) (val y)| := by
    have e : n / σ / σ - imT (val x) (val y) =
        Real.cos (val y) ^ 2 / σ ^ 2 * imT (val x) (val y) := by
      rw [imT, ← hn, eD]; rw [eD] at hD; field_simp; ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h3 : Real.cos (val y) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have h4 : (2 : ℝ) ^ (60 : ℤ) ≤ σ ^ 2 := by
      rw [← sq_abs, pow_two]
      have : (2 : ℝ) ^ (60 : ℤ) ≤ |σ| := (p_le (by norm_num)).trans hS
      exact this.trans (le_mul_of_one_le_left (abs_nonneg _) hS1)
    exact h3.trans (le_trans (by norm_num)
      (mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / 100 * 2 ^ (-53 : ℤ) by positivity)))
  set v := imT (val x) (val y) with hv
  have b2 : |n / σ / σ| ≤ 101 / 100 * |v| := by
    have h3 := abs_sub_abs_le_abs_sub (n / σ / σ) v
    have h4 := mul_le_mul_of_nonneg_right
      (show 1 / 100 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 100 by norm_num) (abs_nonneg v)
    linarith only [h3, h4, ev]
  have b3 : |n / σ / σ| ≤ 1 := by
    rw [abs_div]; exact div_le_one_of_le₀ (b1.trans hS1) (abs_nonneg _)
  have b4 : |val q / val (sh x)| ≤ 2 * |n / σ / σ| + 2 ^ (-1074 : ℤ) := by
    have h3 := abs_sub_abs_le_abs_sub (val q / val (sh x)) (n / σ / σ)
    have h4 := mul_le_mul_of_nonneg_right
      (show 65 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 by norm_num) (abs_nonneg (n / σ / σ))
    have h5 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
    linarith only [h3, h4, h5, e2]
  have b5 : |val q / val (sh x)| ≤ 101 / 100 * |n / σ / σ| + 2 ^ (-1074 : ℤ) := by
    have h3 := abs_sub_abs_le_abs_sub (val q / val (sh x)) (n / σ / σ)
    have h4 := mul_le_mul_of_nonneg_right
      (show 65 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 100 by norm_num) (abs_nonneg (n / σ / σ))
    have h5 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
    linarith only [h3, h4, h5, e2]
  have f2 := F64.div_fin f1 hr.1 hS0 (b4.trans (by
    have h3 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := by
      rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
    have h4 : (3 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (2 : ℤ))
      (p_le (by norm_num))
    refine le_trans ?_ h4
    linarith only [h3, b3]))
  have r2 := rn_abs_err ⟨f2, F64.div_val hr.1 f2⟩
  refine close64_of_rel (k := 9 * 2 ^ (-53 : ℤ)) (j := 2) f2 (by positivity) zero_le_two ?_
    (by norm_num)
  have h3 := abs_add_le (val (q / sh x) - val q / val (sh x)) (val q / val (sh x) - n / σ / σ)
  rw [sub_add_sub_cancel] at h3
  have h4 := abs_add_le (val (q / sh x) - n / σ / σ) (n / σ / σ - v)
  rw [sub_add_sub_cancel] at h4
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left b5 hu
  have h6 := mul_le_mul_of_nonneg_left b2 hu
  have h7 : (2 : ℝ) ^ (-53 : ℤ) * 2 ^ (-1074 : ℤ) ≤ 1 / 100 * 2 ^ (-1074 : ℤ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h8 := mul_nonneg hu (abs_nonneg v)
  have h9 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  zlin [r2, h3, h4, h5, h6, h7, h8, h9, ev, e2]

theorem eta_spec : Fin64 (d64 1) ∧ val (d64 1) = 2 ^ (-1074 : ℤ) := by
  have := F64.of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by push_cast; rw [zpow_neg, one_div]; norm_cast)⟩

/-- The imaginary part from `|x| = 700` up: below the least subnormal. -/
theorem im_far (hs : Sin.SinSpec64CR s) (hc : Cos.CosSpec64CR c) (hy : Fin64 y)
    (h1 : 700 ≤ |val x|) :
    F64.Close64 (n2F s c y * d64 1) (imT (val x) (val y)) 4 := by
  have hN := n2_ok hs hc hy
  set n := Real.sin (val y) * Real.cos (val y) with hn
  have hn1 : |n| ≤ 1 := by
    rw [hn, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans (one_mul _).le
  have hN1 : |val (n2F s c y)| ≤ 2 := by
    have h3 := abs_sub_abs_le_abs_sub (val (n2F s c y)) n
    have h4 := hN.2.trans (mul_le_mul_of_nonneg_right
      (show 31 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 by norm_num) (abs_nonneg _))
    linarith only [h3, h4, hn1]
  have hz : |val (n2F s c y) * val (d64 1)| ≤ 2 * 2 ^ (-1074 : ℤ) := by
    rw [abs_mul, eta_spec.2, abs_of_pos (show (0 : ℝ) < 2 ^ (-1074 : ℤ) by positivity)]
    exact mul_le_mul_of_nonneg_right hN1 (by positivity)
  have hf := F64.mul_fin hN.1 eta_spec.1 (hz.trans (by
    rw [show (2 : ℝ) * 2 ^ (-1074 : ℤ) = 2 ^ (1 : ℤ) * 2 ^ (-1074 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num)]
    exact p_le (by norm_num)))
  have hr := rn_abs_err ⟨hf, F64.mul_val hf⟩
  have hx0 : val x ≠ 0 := by rintro h; rw [h, abs_zero] at h1; norm_num at h1
  have hv : |imT (val x) (val y)| ≤ 2 ^ (-1074 : ℤ) := by
    refine (imT_large _ hx0).trans ?_
    have hS := sinh_700 h1
    have hS1 : (2 : ℝ) ^ (1074 : ℤ) ≤ Real.sinh |val x| ^ 2 := by
      rw [pow_two]
      refine le_trans ?_ (mul_le_mul hS hS (by positivity) (le_trans (by positivity) hS))
      rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
    rw [zpow_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hS1
  refine close64_of_rel (k := 0) (j := 6) hf le_rfl (by norm_num) ?_ (by norm_num)
  have h3 := abs_sub_abs_le_abs_sub (val (n2F s c y * d64 1)) (val (n2F s c y) * val (d64 1))
  have h4 := abs_sub (val (n2F s c y * d64 1)) (imT (val x) (val y))
  have h5 := mul_le_mul_of_nonneg_right
    (show (2 : ℝ) ^ (-53 : ℤ) ≤ 1 by norm_num) (abs_nonneg (val (n2F s c y) * val (d64 1)))
  rw [zero_mul, zero_add]
  generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
  linarith only [hr, h3, h4, h5, hz, hv]

/-- The real part from `|x| = 350` up is `±1`. -/
theorem re_far (y : ℝ) {x : ℝ} (h1 : 350 ≤ |x|) :
    |reT x y - (if x < 0 then -1 else 1)| ≤ 2 ^ (-53 : ℤ) := by
  have hx0 : x ≠ 0 := by rintro h; rw [h, abs_zero] at h1; norm_num at h1
  refine (reT_large y hx0).trans ?_
  have hS := sinh_350 h1
  have hS1 : (2 : ℝ) ^ (60 : ℤ) ≤ Real.sinh |x| ^ 2 := by
    rw [pow_two]
    refine le_trans ?_ (mul_le_mul hS hS (by positivity) (le_trans (by positivity) hS))
    rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
  exact (div_le_div_of_nonneg_left zero_le_two (by positivity) hS1).trans (by norm_num)

end

end Mathri.Complex.Tanh.F64.PE4
