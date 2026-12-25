/-
The parts of `mathri_ctanpi_pe5` off the poles, region by region (`Mathri.Complex.Tanpi.F64.PE5.Core`):

- `|u| ≤ 20`: the quotients by `D`, the real part as `(π/D)·u` below `2^-30`;
- `|u| < 2^-30` where `cos πv = 0`: the real part is `coth πu`, as `1/(πu)`;
- `|u| ≥ 20`: the real part is `±1`, and the imaginary one `sin πv · cos πv / sinh² πu`, below the
  least subnormal from `|u| = 222` up.
-/
module

public import Mathri.Complex.Tanpi.F64.PE5.Core
public import Mathri.Complex.Atanpi.Scale
import Mathri.Complex.Tanh.F64.PE4.Core
import Mathri.F64.Exact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace Mathri.Complex.Tanpi.F64.PE5

open FloatLib.Floats Mathri.Complex.Pi Mathri.Complex.Sinh Mathri.Complex.Tanh
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Atanpi (invPi invPi_spec)

private theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem uu_small : 0 < uu ∧ uu ≤ 1 / 2 ^ 53 := by rw [uu_eq]; norm_num

private theorem u53 : (2 : ℝ) ^ (-53 : ℤ) = uu := rfl

/-- `coth t` is `1/t` within `t²`, relatively. -/
private theorem coth_tiny {t : ℝ} (ht : t ≠ 0) :
    |1 / t - Real.sinh t * Real.cosh t / (Real.sinh t * Real.sinh t)| ≤
      t ^ 2 * |Real.sinh t * Real.cosh t / (Real.sinh t * Real.sinh t)| := by
  wlog hp : 0 < t with H
  · have h := H (t := -t) (neg_ne_zero.2 ht)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) ht))
    rw [Real.sinh_neg, Real.cosh_neg, neg_sq, neg_mul, neg_mul_neg, neg_div, abs_neg, one_div_neg_eq_neg_one_div,
      ← neg_sub', abs_neg] at h
    exact h
  have hs := Real.self_le_sinh_iff.2 hp.le
  have hs0 : 0 < Real.sinh t := lt_of_lt_of_le hp hs
  have hc := Real.cosh_pos t
  have hsc : Real.sinh t ≤ t * Real.cosh t := by
    obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope Real.sinh hp Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hp.ne'] at e
    rw [← e, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) hp.le
    rw [abs_of_pos hx.1, abs_of_pos hp]; exact hx.2.le
  -- `(1 - t²) cosh t ≤ 1`
  have h1 : (1 - t ^ 2) * Real.cosh t ≤ 1 := by
    have a1 := Real.cosh_le_exp_half_sq t
    have a2 := Real.add_one_le_exp (-t ^ 2)
    refine (mul_le_mul_of_nonneg_right (show 1 - t ^ 2 ≤ Real.exp (-t ^ 2) by linarith only [a2])
      hc.le).trans ((mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith only [sq_nonneg t])
  have e : Real.sinh t * Real.cosh t / (Real.sinh t * Real.sinh t) = Real.cosh t / Real.sinh t :=
    mul_div_mul_left _ _ hs0.ne'
  have hq : 0 < Real.cosh t / Real.sinh t := div_pos hc hs0
  have h2 : 1 / t ≤ Real.cosh t / Real.sinh t := by
    rw [div_le_div_iff₀ hp hs0]; linarith only [hsc]
  have h3 : (1 - t ^ 2) * (Real.cosh t / Real.sinh t) ≤ 1 / t := by
    rw [← mul_div_assoc, div_le_div_iff₀ hs0 hp]
    exact mul_le_mul h1 hs hp.le zero_le_one
  rw [e, abs_of_pos hq, abs_of_nonpos (by linarith only [h2])]
  linarith only [h3]

section
variable {sh ch s c : Binary64 → Binary64} {u v : Binary64}

/-- The imaginary part up to `|u| = 20`. -/
theorem im_near (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch)
    (hs : Mathri.Pi.SinPiSpec64 s none) (hc : Mathri.Pi.CosPiSpec64 c none) (hu : Fin64 u)
    (hv : Fin64 v) (h : |val u| ≤ 20)
    (hD : (2 : ℝ) ^ (-200 : ℤ) ≤ den (Real.pi * val u) (Real.pi * val v)) :
    F64.Close64 (s v * c v / dF sh ch c u v) (imT (Real.pi * val u) (Real.pi * val v)) 5 := by
  obtain ⟨rD, -⟩ := d_ok hsh hch hc hu hv h hD
  set D := den (Real.pi * val u) (Real.pi * val v) with eD
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hq : |Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v) / D| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have h1 : |Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans (one_mul _).le
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity)))
    rw [← zpow_add₀ (by norm_num), ← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
  rcases n2_ok hs hc hv with hN | ⟨hN, h9⟩
  · exact (quo hN rD (β := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) hD0.ne' (by rw [zero_mul]) hq).close (by norm_num) (by norm_num) (by norm_num)
  · refine (quo hN rD (β := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hD0.ne' ?_ hq).close (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_pos hD0, eD, den_eq, ← abs_mul_abs_self (Real.cos _)]
    have h1 := mul_le_mul h9 h9 (by norm_num) (abs_nonneg _)
    have h2 := mul_self_nonneg (Real.sinh (Real.pi * val u))
    linarith only [h1, h2]

private theorem cosh_rel_20 (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch)
    (hu : Fin64 u) (h : |val u| ≤ 20) :
    Rel (coshF sh ch u) (Real.cosh (Real.pi * val u)) (3 * uu) :=
  rel_coshF hu (h.trans (by norm_num)) hsh hch

private theorem cosh_sq_le (T Y : ℝ) : |Real.sinh T * Real.cosh T| ≤ den T Y + 1 := by
  have h1 := abs_sinh_le_cosh T
  have hc := Real.cosh_pos T
  rw [abs_mul, abs_of_pos hc]
  have h2 := mul_le_mul_of_nonneg_right h1 hc.le
  have h3 := Real.cosh_sq T
  have h4 := sq_nonneg (Real.cos Y)
  unfold den
  linarith only [h2, h3, h4]

/-- The real part from `2^-30` up to `20`. -/
theorem re_near (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch)
    (hc : Mathri.Pi.CosPiSpec64 c none) (hu : Fin64 u) (hv : Fin64 v) (h : |val u| ≤ 20)
    (h1 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val u|) :
    F64.Close64 (sinhF sh ch u * coshF sh ch u / dF sh ch c u v)
      (reT (Real.pi * val u) (Real.pi * val v)) 5 := by
  have hp := Real.pi_gt_three
  have hσ : (2 : ℝ) ^ (-30 : ℤ) ≤ |Real.sinh (Real.pi * val u)| := by
    refine h1.trans (le_trans ?_ (abs_le_abs_sinh _))
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hp])
  have hD : (2 : ℝ) ^ (-60 : ℤ) ≤ den (Real.pi * val u) (Real.pi * val v) := by
    have h2 := mul_le_mul hσ hσ (by positivity) (abs_nonneg _)
    rw [abs_mul_abs_self, ← zpow_add₀ (by norm_num)] at h2
    rw [den_eq]
    exact le_trans h2 (le_add_of_nonneg_right (mul_self_nonneg _))
  obtain ⟨rD, -⟩ := d_ok hsh hch hc hu hv h ((p_le (by norm_num)).trans hD)
  have rS := s_rel hsh hch hu (h.trans (by norm_num)) ((p_le (by norm_num)).trans hσ)
  have rC := cosh_rel_20 hsh hch hu h
  have hC := hyp_20 h
  have hsc := abs_sinh_le_cosh (Real.pi * val u)
  have hc1 := Real.one_le_cosh (Real.pi * val u)
  have rN : Rel (sinhF sh ch u * coshF sh ch u)
      (Real.sinh (Real.pi * val u) * Real.cosh (Real.pi * val u)) (82 / 10 * uu) := by
    refine rS.mul rC (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num) (.inr ⟨?_, ?_⟩)
      (by rw [u53, uu_eq]; norm_num) <;> rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
    · exact ((p_le (by norm_num)).trans hσ).trans (le_mul_of_one_le_right (abs_nonneg _) hc1)
    · refine (mul_le_mul (hsc.trans hC) hC (Real.cosh_pos _).le (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
  have hD0 : 0 < den (Real.pi * val u) (Real.pi * val v) := lt_of_lt_of_le (by positivity) hD
  refine (quo (Err.of_rel rN) rD (β := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) hD0.ne' (by rw [zero_mul]) ?_).close (by norm_num) (by norm_num) (by norm_num)
  rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have h3 := cosh_sq_le (Real.pi * val u) (Real.pi * val v)
  have h4 := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 ^ (60 : ℤ) by positivity)
  rw [← zpow_add₀ (by norm_num), show (60 : ℤ) + -60 = 0 by norm_num, zpow_zero] at h4
  have h5 : (2 : ℝ) ^ (60 : ℤ) + 1 ≤ 2 ^ (1000 : ℤ) :=
    le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (61 : ℤ)) (p_le (by norm_num))
  have h6 := mul_le_mul_of_nonneg_right h5 hD0.le
  rw [add_mul, one_mul] at h6
  generalize (2 : ℝ) ^ (1000 : ℤ) * _ = q at h6 ⊢
  linarith only [h3, h4, h6]

/-- For a tiny `u`, `sinh πu · cosh πu` against `πu`. -/
private theorem tiny_sc (h : |val u| ≤ 2 ^ (-30 : ℤ)) :
    |Real.pi * val u - Real.sinh (Real.pi * val u) * Real.cosh (Real.pi * val u)| ≤
      1 / 4 * uu * |Real.sinh (Real.pi * val u) * Real.cosh (Real.pi * val u)| := by
  refine (Tanh.F64.PE4.sinh_cosh_tiny _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have h1 : |Real.pi * val u| ≤ 4 * 2 ^ (-30 : ℤ) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul Real.pi_lt_four.le h (abs_nonneg _) (by norm_num)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  exact h2.trans (by rw [uu_eq]; norm_num)

/-- The relative error against a value within `1/4·2^-53`. -/
private theorem rel_trans {w : Binary64} {x y k : ℝ} (h : Rel w x (k * uu)) (hk : 0 ≤ k)
    (hk1 : k ≤ 100) (hxy : |x - y| ≤ 1 / 4 * uu * |y|) : Rel w y ((k + 1 / 2) * uu) := by
  have := (Err.of_rel h).trans hk hk1 hxy
  exact ⟨this.1, by simpa using this.2⟩

/-- The real part below `2^-30`, where `cos πv ≠ 0`. -/
theorem re_tiny (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch)
    (hc : Mathri.Pi.CosPiSpec64 c none) (hu : Fin64 u) (hv : Fin64 v) (h0 : val u ≠ 0)
    (h : |val u| ≤ 2 ^ (-30 : ℤ))
    (hD : (2 : ℝ) ^ (-200 : ℤ) ≤ den (Real.pi * val u) (Real.pi * val v)) :
    F64.Close64 (piH / dF sh ch c u v * u) (reT (Real.pi * val u) (Real.pi * val v)) 5 := by
  obtain ⟨u0, u1⟩ := uu_small
  obtain ⟨rD, hD1⟩ := d_ok hsh hch hc hu hv (h.trans (by norm_num)) hD
  have ht := tiny_sc h
  unfold reT
  set D := den (Real.pi * val u) (Real.pi * val v) with eD
  set P := Real.sinh (Real.pi * val u) * Real.cosh (Real.pi * val u)
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have r1 : Rel (piH / dF sh ch c u v) (Real.pi / D) (125 / 10 * uu) := by
    refine rel_piH.div rD hD0.ne' (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num)
      (.inr ⟨?_, ?_⟩) (by rw [u53, uu_eq]; norm_num) <;>
      rw [abs_div, abs_of_pos hD0, abs_of_pos Real.pi_pos]
    · rw [le_div_iff₀ hD0]
      refine (mul_le_mul_of_nonneg_left hD1 (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]
      refine (p_le (show (-1021 : ℤ) + 185 ≤ 0 by norm_num)).trans ?_
      rw [zpow_zero]; linarith only [Real.pi_gt_three]
    · rw [div_le_iff₀ hD0]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
      rw [← zpow_add₀ (by norm_num)]
      refine le_trans ?_ (p_le (show (2 : ℤ) ≤ 1022 + -200 by norm_num))
      norm_num; exact Real.pi_lt_four.le
  have hx : |Real.pi / D - P / D / val u| ≤ 1 / 4 * uu * |P / D / val u| := by
    have e1 : Real.pi / D - P / D / val u = (Real.pi * val u - P) / (D * val u) := by
      field_simp
    have e2 : P / D / val u = P / (D * val u) := by rw [div_div]
    rw [e1, e2, abs_div, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht (abs_nonneg _)
  have r2 := rel_trans r1 (by norm_num) (by norm_num) hx
  have := close_mul (p := 5) r2 (Rel.exact hu) (by positivity) le_rfl
    (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num)
  rwa [div_mul_cancel₀ _ h0] at this

/-- `1/(πu)`, for `|u| < 2^-30`. -/
def cothF (u : Binary64) : Binary64 := invPi / (u * cUp) * cUp

/-- The real part below `2^-30`, where `cos πv = 0`: `coth πu`. -/
theorem re_coth (hu : Fin64 u) (h0 : val u ≠ 0) (h : |val u| ≤ 2 ^ (-30 : ℤ))
    (hc : Real.cos (Real.pi * val v) = 0) :
    F64.Close64 (cothF u) (reT (Real.pi * val u) (Real.pi * val v)) 5 := by
  obtain ⟨u0, u1⟩ := uu_small
  have hp := Real.pi_pos
  have h100 : val cUp = 2 ^ (100 : ℤ) := by rw [cUp_spec.2, ← zpow_natCast]; norm_num
  have hU0 : 0 < |val u| := abs_pos.2 h0
  have h2 := val_lower64 hu h0
  -- `u·2^100` is exact
  have r1 : Rel (u * cUp) (val u * 2 ^ (100 : ℤ)) (1 * uu) := by
    rw [← h100]
    refine (Rel.exact hu).mul (Rel.exact cUp_spec.1) le_rfl (by norm_num) (.inr ?_)
      (by rw [u53]; linarith only [])
    unfold Nml
    rw [h100, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (100 : ℤ) by positivity)]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
      rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
    · refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
  have ri : Rel invPi (1 / Real.pi) (1 * uu) := by
    refine ⟨invPi_spec.1, ?_⟩
    rw [one_mul, abs_of_pos (show 0 < 1 / Real.pi by positivity)]; exact invPi_spec.2.1
  have hb : val u * (2 : ℝ) ^ (100 : ℤ) ≠ 0 := mul_ne_zero h0 (by positivity)
  have r2 : Rel (invPi / (u * cUp)) (1 / Real.pi / (val u * 2 ^ (100 : ℤ))) (32 / 10 * uu) := by
    refine ri.div r1 hb (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num) (.inr ?_)
      (by rw [u53, uu_eq]; norm_num)
    have hb' : 0 < |val u| * (2 : ℝ) ^ (100 : ℤ) := by positivity
    unfold Nml
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (100 : ℤ) by positivity),
      abs_of_pos (show 0 < 1 / Real.pi by positivity), le_div_iff₀ hb', div_le_iff₀ hb']
    have h4 : (2 : ℝ) ^ (-2 : ℤ) ≤ 1 / Real.pi := by
      rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
      exact one_div_le_one_div_of_le hp Real.pi_lt_four.le
    have h5 : 1 / Real.pi ≤ 1 := by
      rw [div_le_one hp]; linarith only [Real.pi_gt_three]
    constructor
    · refine le_trans ?_ h4
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
    · refine h5.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)))
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_zero (2 : ℝ)]
      exact p_le (by norm_num)
  -- `coth t` against `1/t`
  have ht : Real.pi * val u ≠ 0 := mul_ne_zero hp.ne' h0
  have hS : Real.sinh (Real.pi * val u) ≠ 0 := fun h => ht (Real.sinh_eq_zero.1 h)
  have hx : |1 / Real.pi / (val u * 2 ^ (100 : ℤ)) -
      reT (Real.pi * val u) (Real.pi * val v) / 2 ^ (100 : ℤ)| ≤
      1 / 4 * uu * |reT (Real.pi * val u) (Real.pi * val v) / 2 ^ (100 : ℤ)| := by
    have e : 1 / Real.pi / (val u * 2 ^ (100 : ℤ)) =
        1 / (Real.pi * val u) / 2 ^ (100 : ℤ) := by rw [div_div, div_div, mul_assoc]
    rw [e, ← sub_div, abs_div, abs_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    unfold reT
    rw [den_eq, hc, mul_zero, add_zero]
    have h1 : |Real.pi * val u| ≤ 4 * 2 ^ (-30 : ℤ) := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul Real.pi_lt_four.le h (abs_nonneg _) (by norm_num)
    have := coth_tiny ht
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    exact h2.trans (by rw [uu_eq]; norm_num)
  have r3 := rel_trans r2 (by norm_num) (by norm_num) hx
  have := close_mul (p := 5) r3 (Rel.exact cUp_spec.1) (by positivity) le_rfl
    (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num)
  rwa [h100, div_mul_cancel₀ _ (by positivity)] at this

private theorem sinh_222 {t : ℝ} (h : 222 ≤ |t|) :
    (2 : ℝ) ^ (1000 : ℤ) ≤ |Real.sinh (Real.pi * t)| := by
  have := sinh_ge 1000 (t := Real.pi * t) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_gt_d4.le h (by norm_num) Real.pi_pos.le
    norm_num at this ⊢; linarith only [this])
  exact_mod_cast this

private theorem sinh_20 {t : ℝ} (h : 20 ≤ |t|) :
    (2 : ℝ) ^ (80 : ℤ) ≤ |Real.sinh (Real.pi * t)| := by
  have := sinh_ge 80 (t := Real.pi * t) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_gt_d4.le h (by norm_num) Real.pi_pos.le
    norm_num at this ⊢; linarith only [this])
  exact_mod_cast this

/-- The imaginary part from `|u| = 20` up to `222`. -/
theorem im_mid (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch)
    (hs : Mathri.Pi.SinPiSpec64 s none) (hc : Mathri.Pi.CosPiSpec64 c none) (hu : Fin64 u)
    (hv : Fin64 v) (h1 : 20 ≤ |val u|) (h2 : |val u| ≤ 222) :
    F64.Close64 (s v * c v / sinhF sh ch u / sinhF sh ch u)
      (imT (Real.pi * val u) (Real.pi * val v)) 5 := by
  have hσ := sinh_20 h1
  have rS := s_rel hsh hch hu h2 ((p_le (by norm_num)).trans hσ)
  have hN : Err (s v * c v) (Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)) (32 / 10) 3 := by
    rcases n2_ok hs hc hv with h | ⟨h, -⟩
    · refine ⟨h.1, h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num)
        (by positivity)))⟩
    · exact h
  have hn1 : |Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans (one_mul _).le
  unfold imT
  rw [den_eq]
  set n := Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v) with hn
  set σ := Real.sinh (Real.pi * val u)
  set C := Real.cos (Real.pi * val v)
  have h80 : (200 : ℝ) ≤ |σ| := le_trans (by norm_num) hσ
  have hσ0 : σ ≠ 0 := abs_pos.1 (by linarith only [h80])
  have hbig : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
  have b1 : |n / σ| ≤ 1 := by
    rw [abs_div]; exact div_le_one_of_le₀ (hn1.trans (by linarith only [h80])) (abs_nonneg _)
  have b2 : |n / σ / σ| ≤ 1 := by
    rw [abs_div]; exact div_le_one_of_le₀ (b1.trans (by linarith only [h80])) (abs_nonneg _)
  have q1 := quo hN rS (β := 1 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hσ0 (by linarith only [h80]) (b1.trans hbig)
  have q2 := quo q1 rS (β := 1 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hσ0 (by linarith only [h80]) (b2.trans hbig)
  refine (q2.trans (v' := n / (σ * σ + C * C)) (by norm_num) (by norm_num) ?_).close (by norm_num)
    (by norm_num) (by norm_num)
  have hσ2 : 0 < σ * σ := mul_self_pos.2 hσ0
  have hC2 := mul_self_nonneg C
  have hC1 : C * C ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans (one_mul _).le
  have hD0 : σ * σ + C * C ≠ 0 := (add_pos_of_pos_of_nonneg hσ2 hC2).ne'
  have e : n / σ / σ - n / (σ * σ + C * C) = C * C / (σ * σ) * (n / (σ * σ + C * C)) := by
    field_simp; ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hσ2]
  have h3 := mul_le_mul hσ hσ (by positivity) (abs_nonneg _)
  rw [abs_mul_abs_self, ← zpow_add₀ (by norm_num)] at h3
  refine hC1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3
    (show 0 ≤ 1 / 4 * uu by rw [uu_eq]; norm_num)))
  rw [uu_eq]; norm_num

/-- The imaginary part from `|u| = 222` up: below the least subnormal. -/
theorem im_far (hs : Mathri.Pi.SinPiSpec64 s none) (hc : Mathri.Pi.CosPiSpec64 c none)
    (hv : Fin64 v) (h1 : 222 ≤ |val u|) :
    F64.Close64 (s v * c v * d64 1) (imT (Real.pi * val u) (Real.pi * val v)) 5 := by
  have hN : Err (s v * c v) (Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)) (32 / 10) 3 := by
    rcases n2_ok hs hc hv with h | ⟨h, -⟩
    · refine ⟨h.1, h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num)
        (by positivity)))⟩
    · exact h
  have hn1 : |Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans (one_mul _).le
  set n := Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)
  have he : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have hN1 : |val (s v * c v)| ≤ 2 := by
    have h3 := abs_sub_abs_le_abs_sub (val (s v * c v)) n
    have h4 := hN.2
    have h5 : 32 / 10 * uu * |n| ≤ 1 / 100 * |n| :=
      mul_le_mul_of_nonneg_right (by rw [uu_eq]; norm_num) (abs_nonneg _)
    have h6 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 100 :=
      (p_le (show (-1074 : ℤ) ≤ -10 by norm_num)).trans (by norm_num)
    linarith only [h3, h4, h5, h6, hn1]
  have hz : |val (s v * c v) * val (d64 1)| ≤ 2 * 2 ^ (-1074 : ℤ) := by
    rw [abs_mul, Tanh.F64.PE4.eta_spec.2, abs_of_pos he]
    exact mul_le_mul_of_nonneg_right hN1 he.le
  have hf := F64.mul_fin hN.1 Tanh.F64.PE4.eta_spec.1 (hz.trans (by
    rw [show (2 : ℝ) * 2 ^ (-1074 : ℤ) = 2 ^ (1 : ℤ) * 2 ^ (-1074 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num)]
    exact p_le (by norm_num)))
  have hr := rn_abs_err ⟨hf, F64.mul_val hf⟩
  have hu0 : Real.pi * val u ≠ 0 := by
    refine mul_ne_zero Real.pi_pos.ne' ?_
    rintro h; rw [h, abs_zero] at h1; norm_num at h1
  have hv : |imT (Real.pi * val u) (Real.pi * val v)| ≤ 2 ^ (-1074 : ℤ) := by
    refine (imT_large _ hu0).trans ?_
    have hS := sinh_222 h1
    rw [Real.abs_sinh] at hS
    have hS1 : (2 : ℝ) ^ (1074 : ℤ) ≤ Real.sinh |Real.pi * val u| ^ 2 := by
      rw [pow_two]
      refine le_trans ?_ (mul_le_mul hS hS (by positivity) (le_trans (by positivity) hS))
      rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
    rw [zpow_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hS1
  refine close64_of_rel (k := 0) (j := 6) hf le_rfl (by norm_num) ?_ (by norm_num)
  have h3 := abs_sub_abs_le_abs_sub (val (s v * c v * d64 1)) (val (s v * c v) * val (d64 1))
  have h4 := abs_sub (val (s v * c v * d64 1)) (imT (Real.pi * val u) (Real.pi * val v))
  have h5 := mul_le_mul_of_nonneg_right
    (show (2 : ℝ) ^ (-53 : ℤ) ≤ 1 by norm_num) (abs_nonneg (val (s v * c v) * val (d64 1)))
  rw [zero_mul, zero_add]
  generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
  linarith only [hr, h3, h4, h5, hz, hv]

/-- The real part from `|u| = 20` up is `±1`. -/
theorem re_far (Y : ℝ) {t : ℝ} (h1 : 20 ≤ |t|) :
    |reT (Real.pi * t) Y - (if t < 0 then -1 else 1)| ≤ 2 ^ (-53 : ℤ) := by
  have hp := Real.pi_pos
  have ht : t ≠ 0 := by rintro h; rw [h, abs_zero] at h1; norm_num at h1
  have h := reT_large Y (mul_ne_zero hp.ne' ht)
  have e : (Real.pi * t < 0) = (t < 0) := by
    rw [eq_iff_iff]
    exact ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg hp.le (not_lt.1 h'))),
      fun h => mul_neg_of_pos_of_neg hp h⟩
  simp only [e] at h
  refine h.trans ?_
  have hS := sinh_20 h1
  rw [Real.abs_sinh] at hS
  have hS1 : (2 : ℝ) ^ (60 : ℤ) ≤ Real.sinh |Real.pi * t| ^ 2 := by
    rw [pow_two]
    refine le_trans ?_ (mul_le_mul hS hS (by positivity) (le_trans (by positivity) hS))
    rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
  exact (div_le_div_of_nonneg_left zero_le_two (by positivity) hS1).trans (by norm_num)

end

end Mathri.Complex.Tanpi.F64.PE5
