/-
`E₁` on the reals (`expintE1R`), for the kernels of `expint_e1`.

* `abs_series_sub_le`: `E₁(x) + ln x - Σ_{k<n} (-1)^k x^(k+1)/((k+1)(k+1)!)` is nearly constant, since its
  derivative is the remainder of a series of `e^(-x)`. The constant is `-γ`; its value comes from any
  `X` where `E₁(X)` is negligible, and nothing else is needed of `γ`.
* `far_spec`: for `x ≥ 4`, `e^(-x)·p(7/(2x) - 7/16)/x` for a polynomial `p`, from a check on rationals of
  its residual in the differential equation: a barrier from `∞` down.
-/
module

public import Mathri.Special.ExpintE1.Spec
public import Mathri.Special.Shi.Real
import Mathri.Real.ErfcxTay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathri.Special.ExpintE1

open Mathri.Real MeasureTheory

/-! ## `E₁` -/

theorem integrableOn_e1 {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-t) / t) (Set.Ioi x) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi x).div_const x) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id
      (hx.trans ht).ne').continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hx.trans ht
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) ht0)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx (le_of_lt ht)

theorem expintE1R_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ expintE1R x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    (div_pos (Real.exp_pos _) (hx.trans ht)).le

theorem expintE1R_le {x : ℝ} (hx : 0 < x) : expintE1R x ≤ Real.exp (-x) / x := by
  have h := setIntegral_mono_on (integrableOn_e1 hx) ((integrableOn_exp_neg_Ioi x).div_const x)
    measurableSet_Ioi (fun t ht =>
      div_le_div_of_nonneg_left (Real.exp_pos _).le hx (le_of_lt ht))
  rw [integral_div, integral_exp_neg_Ioi] at h
  exact h

theorem hasDerivAt_e1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt expintE1R (-(Real.exp (-x) / x)) x := by
  have ha : 0 < x / 2 := by positivity
  have hc : ∀ t : ℝ, 0 < t → ContinuousAt (fun t : ℝ => Real.exp (-t) / t) t := fun t ht =>
    (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id ht.ne'
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume (x / 2) x := by
    refine ContinuousOn.intervalIntegrable fun t ht => (hc t ?_).continuousWithinAt
    rw [Set.uIcc_of_le (by linarith only [hx])] at ht
    exact ha.trans_le ht.1
  have hm : StronglyMeasurableAtFilter (fun t : ℝ => Real.exp (-t) / t) (nhds x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun t ht => hc t ht) x hx
  have h := (intervalIntegral.integral_hasDerivAt_right hint hm (hc x hx)).const_sub
    (expintE1R (x / 2))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  have := intervalIntegral.integral_interval_add_Ioi (integrableOn_e1 ha) (integrableOn_e1 hy)
  unfold expintE1R
  linarith only [this]

theorem expintE1R_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : expintE1R y ≤ expintE1R x := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
    (fun t ht => (hasDerivAt_e1 (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => ((hasDerivAt_e1 (hx.trans_le (interior_subset ht).1)).differentiableAt
      ).differentiableWithinAt) (fun t ht => ?_) (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
  have ht0 : 0 < t := hx.trans_le (interior_subset ht).1
  rw [(hasDerivAt_e1 ht0).deriv]
  exact neg_nonpos.2 (div_pos (Real.exp_pos _) ht0).le

/-! ## The series -/

/-- The coefficient `(-1)^k/((k+1)(k+1)!)`. -/
def einC (k : ℕ) : ℚ := (-1) ^ k / ((k + 1) * (k + 1).factorial)

/-- `Σ_{k<n} (-1)^k x^(k+1)/((k+1)(k+1)!)`. -/
noncomputable def ein (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (einC k : ℝ) * x ^ (k + 1)

theorem hasDerivAt_ein (n : ℕ) (x : ℝ) :
    HasDerivAt (ein n) (∑ k ∈ Finset.range n, (-1) ^ k * x ^ k / ((k + 1).factorial : ℝ)) x := by
  unfold ein
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine ((hasDerivAt_pow (k + 1) x).const_mul (einC k : ℝ)).congr_deriv ?_
  have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  unfold einC; push_cast; field_simp

/-- `E₁ + ln - ein n` moves little on `(0, X]`. -/
theorem abs_series_sub_le {n : ℕ} {X ε : ℝ}
    (hε : X ^ n / (n + 1).factorial * Real.exp X ≤ ε) {x : ℝ} (h0 : 0 < x) (hx : x ≤ X) :
    |(expintE1R X + Real.log X - ein n X) - (expintE1R x + Real.log x - ein n x)| ≤
      ε * (X - x) := by
  refine Mathri.Special.Shi.barrier
    (D := fun t => (expintE1R t + Real.log t - ein n t) - (expintE1R x + Real.log x - ein n x))
    (D' := fun t => -(Real.exp (-t) / t) + t⁻¹ -
      ∑ k ∈ Finset.range n, (-1) ^ k * t ^ k / ((k + 1).factorial : ℝ))
    (B := fun t => ε * (t - x)) (B' := fun _ => ε) hx
    (fun t ht => (((hasDerivAt_e1 (h0.trans_le ht.1)).add
      (Real.hasDerivAt_log (h0.trans_le ht.1).ne')).sub (hasDerivAt_ein n t)).sub_const _)
    (fun t _ => by simpa using ((hasDerivAt_id t).sub_const x).const_mul ε) (fun t ht => ?_)
    (by simp)
  have ht0 : 0 < t := h0.trans ht.1
  have h := abs_exp_sub_sum_le (-t) (n + 1)
  rw [abs_neg, abs_of_pos ht0, Finset.sum_range_succ'] at h
  have e : -(Real.exp (-t) / t) + t⁻¹ -
      ∑ k ∈ Finset.range n, (-1) ^ k * t ^ k / ((k + 1).factorial : ℝ) =
      -(Real.exp (-t) - (∑ k ∈ Finset.range n, (-t) ^ (k + 1) / ((k + 1).factorial : ℝ) +
        (-t) ^ 0 / (Nat.factorial 0 : ℝ))) / t := by
    have e1 : ∑ k ∈ Finset.range n, (-t) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        -t * ∑ k ∈ Finset.range n, (-1) ^ k * t ^ k / ((k + 1).factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, neg_pow]; ring
    rw [e1]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos ht0]
  refine le_trans ?_ hε
  have htX : t ≤ X := ht.2.le
  rw [div_le_iff₀ ht0]
  refine h.trans ?_
  rw [pow_succ, mul_div_right_comm, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.2 htX) (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (ht0.le.trans htX) _) (by positivity))) ht0.le
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0.le htX _) (by positivity)

/-! ## Large `x` -/

/-- `7/2·(p - 1) + w·p + w²·p'` at `w = 7/16 + t`, for `p` in `t`: `7/2` times the residual. -/
def farRes (p : List ℚ) : List ℚ :=
  padd (psmul (7 / 2) (padd p [-1]))
    (pmul [7 / 16, 1] (padd p (pmul [7 / 16, 1] (Mathri.Special.Dawson.dpoly p))))

/-- The derivative of `e^(-x)·p(7/(2x) - 7/16)/x`. -/
theorem hasDerivAt_far (p : List ℚ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => Real.exp (-x) * pv p (7 / 2 / x - 7 / 16) / x)
      (-(Real.exp (-x) / x * (pv (farRes p) (7 / 2 / x - 7 / 16) / (7 / 2) + 1))) x := by
  have h1 : HasDerivAt (fun x : ℝ => 7 / 2 / x - 7 / 16) (-(7 / 2) / x ^ 2) x := by
    refine (((hasDerivAt_inv hx.ne').const_mul (7 / 2 : ℝ)).sub_const (7 / 16 : ℝ)).congr_deriv ?_
    ring
  have h2 := (Mathri.Special.Dawson.hasDerivAt_dpoly p (7 / 2 / x - 7 / 16)).comp x h1
  have h3 := ((hasDerivAt_neg x).exp.mul h2).div (hasDerivAt_id x) hx.ne'
  refine h3.congr_deriv ?_
  simp only [farRes, pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil, id_eq, Pi.mul_apply,
    Function.comp_apply]
  push_cast
  field_simp
  ring

/-- **Large `x`.** -/
theorem far_spec {p : List ℚ} {κ : ℚ} (hκ : 0 ≤ κ) {n : ℕ}
    (hr : pbnd (farRes p) (-(7 / 16)) (7 / (8 * n)) n ≤ 7 / 2 * κ) (hn : 0 < n)
    (hp : pabs p (7 / 16) ≤ 8) {x : ℝ} (hx : 4 ≤ x) :
    |Real.exp (-x) * pv p (7 / 2 / x - 7 / 16) / x - expintE1R x| ≤ κ * (Real.exp (-x) / x) := by
  have hκ' : (0 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  have hp' := (Rat.cast_le (K := ℝ)).2 hp
  push_cast at hr' hp'
  set D := fun x => Real.exp (-x) * pv p (7 / 2 / x - 7 / 16) / x - expintE1R x with hD
  -- the bound up to the value at `M`
  have key : ∀ M : ℝ, x ≤ M → |D x| ≤ κ * (Real.exp (-x) / x) + 9 * Real.exp (-M) := by
    intro M hM
    have hM4 : 4 ≤ M := hx.trans hM
    have hM0 : 0 < M := by linarith only [hM4]
    have hd : ∀ t : ℝ, 4 ≤ t → HasDerivAt D
        (-(Real.exp (-t) / t * (pv (farRes p) (7 / 2 / t - 7 / 16) / (7 / 2)))) t := by
      intro t ht
      have ht0 : 0 < t := by linarith only [ht]
      exact ((hasDerivAt_far p ht0).sub (hasDerivAt_e1 ht0)).congr_deriv (by ring)
    have hb : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => κ * (Real.exp (-t) / t))
        (-(Real.exp (-t) / t * (κ * (1 + 1 / t)))) t := by
      intro t ht0
      refine ((((hasDerivAt_neg t).exp).div (hasDerivAt_id t) ht0.ne').const_mul
        (κ : ℝ)).congr_deriv ?_
      simp only [id_eq]; field_simp; ring
    -- reversed in `t`
    have hrev := Mathri.Special.Shi.barrier (a := -M) (b := -x) (by linarith only [hM])
      (D := fun s => D (-s)) (D' := fun s => -(-(Real.exp (- -s) / -s *
        (pv (farRes p) (7 / 2 / -s - 7 / 16) / (7 / 2)))))
      (B := fun s => κ * (Real.exp (- -s) / -s) + 9 * Real.exp (-M))
      (B' := fun s => -(-(Real.exp (- -s) / -s * (κ * (1 + 1 / -s)))))
      (fun s hs => by
        have := (hd (-s) (by linarith only [hs.2, hx])).comp s (hasDerivAt_neg s)
        exact this.congr_deriv (by ring))
      (fun s hs => by
        have := ((hb (-s) (by linarith only [hs.2, hx])).comp s (hasDerivAt_neg s)).add_const
          (9 * Real.exp (-M))
        exact this.congr_deriv (by ring))
      (fun s hs => by
        rw [neg_neg, neg_neg (Real.exp (- -s) / -s * (κ * (1 + 1 / -s)))]
        obtain ⟨t, rfl⟩ : ∃ t, s = -t := ⟨-s, (neg_neg s).symm⟩
        rw [neg_neg t]
        have ht : 4 ≤ t := by linarith only [hs.2, hx]
        have ht0 : 0 < t := by linarith only [ht]
        have hE : 0 < Real.exp (-t) / t := div_pos (Real.exp_pos _) ht0
        have hw0 : 0 < 7 / 2 / t := by positivity
        have hw1 : 7 / 2 / t ≤ 7 / 8 := by rw [div_le_iff₀ ht0]; linarith only [ht]
        have hq := abs_pv_le_pbnd (farRes p) (w := 7 / (8 * n)) (by positivity) n
          (-(7 / 16)) (s := 7 / 2 / t - 7 / 16) (by push_cast; linarith only [hw0]) (by
            have e : (n : ℝ) * ((7 / (8 * n) : ℚ) : ℝ) = 7 / 8 := by push_cast; field_simp
            rw [e]; push_cast; linarith only [hw1])
        rw [abs_mul, abs_of_pos hE, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ hE.le
        have h1 := hq.trans hr'
        have h2 : 0 ≤ κ * (1 / t) := mul_nonneg hκ' (by positivity)
        rw [div_le_iff₀ (by norm_num)]
        linarith only [h1, h2])
      (by
        rw [neg_neg]
        have hE := Real.exp_pos (-M)
        have hEM : Real.exp (-M) / M ≤ Real.exp (-M) := div_le_self hE.le (by linarith only [hM4])
        have hEM0 : 0 < Real.exp (-M) / M := div_pos hE hM0
        have hw0 : 0 < 7 / 2 / M := by positivity
        have hw1 : 7 / 2 / M ≤ 7 / 8 := by rw [div_le_iff₀ hM0]; linarith only [hM4]
        have hq := abs_pv_le (r := 7 / 16) (s := 7 / 2 / M - 7 / 16) (by
          push_cast; rw [abs_le]; constructor <;> linarith only [hw0, hw1]) p
        have h1 : |Real.exp (-M) * pv p (7 / 2 / M - 7 / 16) / M| ≤ Real.exp (-M) / M * 8 := by
          rw [mul_div_right_comm, abs_mul, abs_of_pos hEM0]
          exact mul_le_mul_of_nonneg_left (hq.trans hp') hEM0.le
        have h2 := expintE1R_le hM0
        have h3 := expintE1R_nonneg hM0
        have h4 := abs_sub (Real.exp (-M) * pv p (7 / 2 / M - 7 / 16) / M) (expintE1R M)
        rw [abs_of_nonneg h3] at h4
        have h5 : 0 ≤ κ * (Real.exp (-M) / M) := mul_nonneg hκ' hEM0.le
        show |Real.exp (-M) * pv p (7 / 2 / M - 7 / 16) / M - expintE1R M| ≤ _
        linarith only [h1, h2, h4, h5, hEM])
    simpa only [neg_neg] using hrev
  refine ge_of_tendsto (x := Filter.atTop)
    (f := fun M : ℝ => κ * (Real.exp (-x) / x) + 9 * Real.exp (-M)) ?_
    ((Filter.eventually_ge_atTop x).mono key)
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 9).const_add
    ((κ : ℝ) * (Real.exp (-x) / x))
  simpa using h

end Mathri.Special.ExpintE1
