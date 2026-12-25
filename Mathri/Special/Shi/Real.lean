/-
`Shi` on the reals (`shiR`), for the kernels of `shi`.

* `barrier`: a function whose derivative stays below that of `B` in magnitude stays within `B`.
* `abs_series_sub_le`: the partial sums of `Σ_k x^(2k+1)/((2k+1)(2k+1)!)`.
* `far_spec`: on `[12, 96]`, `e^x·p(12/x - 9/16)/x` for a polynomial `p`, from a check on rationals of
  its residual in the differential equation and of its value at `12`.
-/
module

public import Mathri.Special.Shi.Spec
public import Mathri.Special.Dawson.Real
import Mathri.Real.ErfcxTay
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathri.Special.Shi

open Mathri.Real

/-- **A barrier.** -/
theorem barrier {a b : ℝ} (hab : a ≤ b) {D D' B B' : ℝ → ℝ}
    (hD : ∀ t ∈ Set.Icc a b, HasDerivAt D (D' t) t) (hB : ∀ t ∈ Set.Icc a b, HasDerivAt B (B' t) t)
    (h : ∀ t ∈ Set.Ioo a b, |D' t| ≤ B' t) (h0 : |D a| ≤ B a) : |D b| ≤ B b := by
  have key : ∀ s : ℝ, |s| = 1 → B a + s * D a ≤ B b + s * D b := by
    intro s hs
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun t => B t + s * D t) (B' t + s * D' t) t :=
      fun t ht => (hB t ht).add ((hD t ht).const_mul s)
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).differentiableAt).differentiableWithinAt)
      (fun t ht => ?_) (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
    rw [interior_Icc] at ht
    rw [(hd t (Set.Ioo_subset_Icc_self ht)).deriv]
    have h1 := h t ht
    have h2 := neg_abs_le (s * D' t)
    rw [abs_mul, hs, one_mul] at h2
    linarith only [h1, h2]
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 h0
  rw [abs_le]; constructor <;> linarith only [k1, k2, h1, h2]

/-! ## `Shi` -/

theorem shiR_eq (x : ℝ) : shiR x = ∫ t in (0 : ℝ)..x, dslope Real.sinh 0 t := by
  unfold shiR
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simp
  filter_upwards [this] with t ht _
  rw [dslope_of_ne _ ht, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]

theorem hasDerivAt_shiR (x : ℝ) : HasDerivAt shiR (dslope Real.sinh 0 x) x := by
  have hc : Continuous (dslope Real.sinh 0) := by
    rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨Real.continuous_sinh.continuousOn, Real.differentiable_sinh 0⟩
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall shiR_eq)

theorem hasDerivAt_shiR_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt shiR (Real.sinh x / x) x := by
  have h := hasDerivAt_shiR x
  rwa [dslope_of_ne _ hx.ne', slope_def_field, Real.sinh_zero, sub_zero, sub_zero] at h

theorem shiR_zero : shiR 0 = 0 := by unfold shiR; exact intervalIntegral.integral_same

theorem shiR_neg (x : ℝ) : shiR (-x) = -shiR x := by
  unfold shiR
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t : ℝ => Real.sinh t / t
  simp only [Real.sinh_neg, neg_div_neg_eq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- `Shi(x) - x` increases on `[0, ∞)`. -/
theorem shiR_sub_le {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : shiR x - x ≤ shiR y - y := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => shiR t - t) (dslope Real.sinh 0 t - 1) t :=
    fun t => (hasDerivAt_shiR t).sub (hasDerivAt_id t)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_) h0
    (h0.trans h) h
  rw [interior_Ici] at ht
  have ht' : 0 < t := ht
  rw [(hd t).deriv, dslope_of_ne _ ht'.ne', slope_def_field, Real.sinh_zero, sub_zero, sub_zero,
    sub_nonneg, le_div_iff₀ ht', one_mul]
  exact Real.self_le_sinh_iff.2 ht'.le

theorem shiR_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : shiR x ≤ shiR y := by
  linarith only [shiR_sub_le h0 h, h]

theorem le_shiR {x : ℝ} (h : 0 ≤ x) : x ≤ shiR x := by
  have := shiR_sub_le le_rfl h
  rw [shiR_zero] at this; linarith only [this]

/-! ## The series -/

/-- The coefficient `1/((2k+1)(2k+1)!)`. -/
def serC (k : ℕ) : ℚ := 1 / ((2 * k + 1) * (2 * k + 1).factorial)

theorem abs_sinh_sub_le (t : ℝ) (n : ℕ) :
    |Real.sinh t - ∑ k ∈ Finset.range n, t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      |t| ^ (2 * n) / (2 * n).factorial * Real.exp |t| := by
  have e : ∑ k ∈ Finset.range n, t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
      ((∑ k ∈ Finset.range (2 * n), t ^ k / (k.factorial : ℝ)) -
        ∑ k ∈ Finset.range (2 * n), (-t) ^ k / (k.factorial : ℝ)) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      simp only [Finset.sum_range_succ]
      rw [Even.neg_pow (even_two_mul n), Odd.neg_pow (odd_two_mul_add_one n)]
      ring
  have h1 := abs_exp_sub_sum_le t (2 * n)
  have h2 := abs_exp_sub_sum_le (-t) (2 * n)
  rw [abs_neg] at h2
  rw [e, Real.sinh_eq]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]

/-- **The series** up to `X`, where the first term left out is small. -/
theorem abs_series_sub_le {n : ℕ} (hn : 0 < n) {X ε : ℝ} (hX : 0 ≤ X)
    (hε : X ^ (2 * n - 1) / (2 * n).factorial * Real.exp X ≤ ε) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) :
    |∑ k ∈ Finset.range n, serC k * x ^ (2 * k + 1) - shiR x| ≤ ε * x := by
  refine barrier (D := fun x => ∑ k ∈ Finset.range n, serC k * x ^ (2 * k + 1) - shiR x)
    (D' := fun t => ∑ k ∈ Finset.range n, t ^ (2 * k) / ((2 * k + 1).factorial : ℝ) -
      dslope Real.sinh 0 t)
    (B := fun x => ε * x) (B' := fun _ => ε) h0 (fun t _ => ?_) (fun t _ => ?_) (fun t ht => ?_)
    (by simp [shiR_zero])
  · refine HasDerivAt.sub (HasDerivAt.fun_sum fun k _ => ?_) (hasDerivAt_shiR t)
    refine ((hasDerivAt_pow (2 * k + 1) t).const_mul (serC k : ℝ)).congr_deriv ?_
    have hf : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    unfold serC; push_cast; field_simp
  · simpa using (hasDerivAt_id t).const_mul ε
  · have ht0 : 0 < t := ht.1
    rw [dslope_of_ne _ ht0.ne', slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
    have h := abs_sinh_sub_le t n
    rw [abs_of_pos ht0] at h
    have e : ∑ k ∈ Finset.range n, t ^ (2 * k) / ((2 * k + 1).factorial : ℝ) - Real.sinh t / t =
        -(Real.sinh t - ∑ k ∈ Finset.range n, t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) / t := by
      rw [neg_sub, sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; field_simp
    rw [e, abs_div, abs_neg, abs_of_pos ht0]
    refine le_trans ?_ hε
    have htX : t ≤ X := ht.2.le.trans hx
    rw [div_le_iff₀ ht0]
    refine h.trans ?_
    have e2 : t ^ (2 * n) = t ^ (2 * n - 1) * t := by rw [← pow_succ]; congr 1; omega
    rw [e2, mul_div_right_comm, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.2 htX) (Real.exp_pos _).le
      (by positivity)) ht0.le
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0.le htX _) (by positivity)

/-! ## Large `x` -/

/-- `12·(p - 1/2) - w·p - w²·p'` at `w = c + t`, for `p` in `t`: `12` times the residual. -/
def farRes (p : List ℚ) (φ c : ℚ) : List ℚ :=
  padd (psmul 12 (padd p [-φ]))
    (psmul (-1) (pmul [c, 1] (padd p (pmul [c, 1] (Mathri.Special.Dawson.dpoly p)))))

/-- The derivative of `e^x·p(12/x - c)/x`. -/
theorem hasDerivAt_far (p : List ℚ) (φ c : ℚ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => Real.exp x * pv p (12 / x - c) / x)
      (Real.exp x / x * (pv (farRes p φ c) (12 / x - c) / 12 + φ)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 12 / x - c) (-12 / x ^ 2) x := by
    refine (((hasDerivAt_inv hx.ne').const_mul (12 : ℝ)).sub_const (c : ℝ)).congr_deriv ?_
    ring
  have h2 := (Mathri.Special.Dawson.hasDerivAt_dpoly p (12 / x - c)).comp x h1
  have h3 := ((Real.hasDerivAt_exp x).mul h2).div (hasDerivAt_id x) hx.ne'
  refine h3.congr_deriv ?_
  simp only [farRes, pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil, id_eq, Pi.mul_apply,
    Function.comp_apply]
  push_cast
  field_simp
  ring

/-- `κ·e^x/x`. -/
theorem hasDerivAt_expDiv (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => κ * (Real.exp x / x)) (Real.exp x / x * (κ * (1 - 1 / x))) x := by
  refine (((Real.hasDerivAt_exp x).div (hasDerivAt_id x) hx.ne').const_mul κ).congr_deriv ?_
  simp only [id_eq]; field_simp

/-- **Large `x`**, `12 ≤ x ≤ 96`. -/
theorem far_spec {p : List ℚ} {κ : ℚ} (hκ : 0 ≤ κ) {n : ℕ}
    (hr : pbnd (farRes p (1 / 2) (9 / 16)) (-(7 / 16)) (7 / (8 * n)) n ≤ 11 * κ - 1 / 2 ^ 31)
    (hn : 0 < n)
    (h0 : |Real.exp 12 * pv p (7 / 16) / 12 - shiR 12| ≤ κ * (Real.exp 12 / 12)) {x : ℝ}
    (hx : 12 ≤ x) (hx2 : x ≤ 96) :
    |Real.exp x * pv p (12 / x - 9 / 16) / x - shiR x| ≤ κ * (Real.exp x / x) := by
  have hc : ((9 / 16 : ℚ) : ℝ) = 9 / 16 := by push_cast; rfl
  have hκ' : (0 : ℝ) ≤ κ := by exact_mod_cast hκ
  refine barrier (D := fun x => Real.exp x * pv p (12 / x - 9 / 16) / x - shiR x)
    (B := fun x => κ * (Real.exp x / x)) hx
    (fun t ht => HasDerivAt.sub (by
      have := hasDerivAt_far p (1 / 2) (9 / 16) (by linarith only [ht.1] : 0 < t)
      rwa [hc] at this) (hasDerivAt_shiR_of_pos (by linarith only [ht.1])))
    (fun t ht => hasDerivAt_expDiv κ (by linarith only [ht.1])) (fun t ht => ?_) (by
      show |Real.exp 12 * pv p (12 / 12 - 9 / 16) / 12 - shiR 12| ≤ κ * (Real.exp 12 / 12)
      rw [show (12 : ℝ) / 12 - 9 / 16 = 7 / 16 by norm_num]; exact h0)
  have h12 : 12 < t := ht.1
  have ht0 : 0 < t := by linarith only [h12]
  have h96 : t ≤ 96 := ht.2.le.trans hx2
  have hEt : 0 < Real.exp t / t := div_pos (Real.exp_pos t) ht0
  have hw1 : 1 / 8 ≤ 12 / t := by rw [le_div_iff₀ ht0]; linarith only [h96]
  have hw2 : 12 / t ≤ 1 := by rw [div_le_iff₀ ht0]; linarith only [h12]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := abs_pv_le_pbnd (farRes p (1 / 2) (9 / 16)) (w := 7 / (8 * n)) (by positivity) n
    (-(7 / 16)) (s := 12 / t - 9 / 16) (by push_cast; linarith only [hw1]) (by
      have e : (n : ℝ) * ((7 / (8 * n) : ℚ) : ℝ) = 7 / 8 := by push_cast; field_simp
      rw [e]; push_cast; linarith only [hw2])
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  push_cast at hr' hb
  have hE : Real.exp (-t) * Real.exp (-t) ≤ 1 / 2 ^ 34 := by
    rw [← Real.exp_add]
    have h7 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]
    calc Real.exp (-t + -t) ≤ Real.exp (-((24 : ℕ) * 1)) :=
          Real.exp_le_exp.2 (by push_cast; linarith only [h12])
      _ = (Real.exp 1 ^ 24)⁻¹ := by rw [Real.exp_neg, Real.exp_nat_mul]
      _ ≤ ((2.7 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h7 _)
      _ ≤ _ := by norm_num
  have hE0 : 0 < Real.exp (-t) * Real.exp (-t) := by positivity
  set R := pv (farRes p (1 / 2) (9 / 16)) (12 / t - 9 / 16)
  have hs : Real.sinh t / t = Real.exp t / t * ((1 - Real.exp (-t) * Real.exp (-t)) / 2) := by
    rw [Real.sinh_eq]
    have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (Real.exp (-t) / (2 * t)) * this
  have h1t : 1 / t ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) h12.le
  have hk1 := mul_le_mul_of_nonneg_left h1t hκ'
  rw [hs, ← mul_sub, abs_mul, abs_of_pos hEt]
  refine mul_le_mul_of_nonneg_left ?_ hEt.le
  obtain ⟨b1, b2⟩ := abs_le.1 (hb.trans hr')
  push_cast
  rw [abs_le]; constructor <;> linarith only [b1, b2, hE, hE0, hk1]

end Mathri.Special.Shi
