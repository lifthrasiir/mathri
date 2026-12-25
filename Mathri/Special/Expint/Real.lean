/-
`Ei` on the reals (`expintR`), for the kernels of `expint`.

* `binR x = ∫₀ˣ (e^t - 1)/t dt`, and the constant `cR = E₁(x) + ln x + binR(-x)` (which is `-γ`; no
  property of `γ` is used).
* `expintR_eq`: the principal value is `binR x + ln x - cR`, on both sides of `0`; so `Ei(-x) = -E₁(x)`
  (`expintR_neg`).
* `abs_bin_sub_le`: the partial sums of `binR x = Σ_k x^(k+1)/((k+1)(k+1)!)`.
* `far_spec`: on `[12, 96]`, `e^x·p(12/x - 9/16)/x` for a polynomial `p`.
-/
module

public import Mathri.Special.Expint.Spec
public import Mathri.Special.ExpintE1.Real
import Mathri.Real.ErfcxTay
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.Real MeasureTheory
open Mathri.Special.ExpintE1 (expintE1R hasDerivAt_e1 integrableOn_e1)

/-- `∫₀ˣ (e^t - 1)/t dt`. -/
noncomputable def binR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, dslope Real.exp 0 t

theorem hasDerivAt_binR (x : ℝ) : HasDerivAt binR (dslope Real.exp 0 x) x := by
  have hc : Continuous (dslope Real.exp 0) := by
    rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp 0⟩
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem dslope_exp {x : ℝ} (hx : x ≠ 0) : dslope Real.exp 0 x = (Real.exp x - 1) / x := by
  rw [dslope_of_ne _ hx, slope_def_field, Real.exp_zero, sub_zero]

theorem binR_zero : binR 0 = 0 := by unfold binR; exact intervalIntegral.integral_same

/-- The constant `-γ`. -/
noncomputable def cR : ℝ := expintE1R 1 + Real.log 1 + binR (-1)

theorem cR_eq {x : ℝ} (hx : 0 < x) : expintE1R x + Real.log x + binR (-x) = cR := by
  have hd : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => expintE1R t + Real.log t + binR (-t)) 0 t := by
    intro t ht
    have h := ((hasDerivAt_e1 ht).add (Real.hasDerivAt_log ht.ne')).add
      ((hasDerivAt_binR (-t)).comp t (hasDerivAt_neg t))
    refine h.congr_deriv ?_
    rw [dslope_exp (neg_ne_zero.2 ht.ne')]
    field_simp; ring
  have key : ∀ a b : ℝ, 0 < a → a ≤ b → expintE1R a + Real.log a + binR (-a) =
      expintE1R b + Real.log b + binR (-b) := by
    intro a b ha hab
    have h := Mathri.Special.Shi.barrier hab
      (D := fun t => (expintE1R t + Real.log t + binR (-t)) - (expintE1R a + Real.log a + binR (-a)))
      (D' := fun _ => 0) (B := fun _ => 0) (B' := fun _ => 0)
      (fun t ht => (hd t (ha.trans_le ht.1)).sub_const _) (fun t _ => hasDerivAt_const t _)
      (fun t _ => by simp) (by simp)
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 h)).symm
  unfold cR
  rcases le_total x 1 with h | h
  · exact key x 1 hx h
  · exact (key 1 x one_pos h).symm

/-! ## The principal value -/

private theorem intOn_neg {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp t / t) (Set.Iic (-x)) := by
  have h : IntegrableOn (fun t => -(Real.exp (-t) / t)) (Set.Ici x) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_e1 hx)).neg
  rw [show Set.Ici x = Set.Ici (- -x) by rw [neg_neg]] at h
  have h2 := h.comp_neg_Iic
  refine h2.congr_fun (fun t _ => ?_) measurableSet_Iic
  simp only [neg_neg, div_neg]

private theorem int_neg (x : ℝ) : ∫ t in Set.Iic (-x), Real.exp t / t = -expintE1R x := by
  have h := integral_comp_neg_Iic (-x) fun t : ℝ => -(Real.exp (-t) / t)
  rw [neg_neg] at h
  have h2 : ∫ t in Set.Ioi x, -(Real.exp (-t) / t) = -expintE1R x := integral_neg _
  rw [← h2, ← h]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  simp only [neg_neg, div_neg]

/-- **`Ei` in closed form.** -/
theorem expintR_eq {x : ℝ} (hx : x ≠ 0) : expintR x = binR x + Real.log x - cR := by
  unfold expintR
  refine Filter.Tendsto.limUnder_eq ?_
  rcases lt_or_gt_of_ne hx with h | h
  · have hp : 0 < -x := neg_pos.2 h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
    have hs : Set.Iic x \ Set.Ioo (-ε) ε = Set.Iic (- -x) := by
      rw [neg_neg]
      refine sdiff_eq_left.2 (Set.disjoint_left.2 fun t ht ht2 => ?_)
      have h1 : t ≤ x := ht
      linarith only [h1, ht2.1, hε.2]
    rw [hs, int_neg]
    have := cR_eq hp
    rw [neg_neg, Real.log_neg_eq_log] at this
    linarith only [this]
  · have hcont : Continuous binR :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_binR t).continuousAt
    have ht : Filter.Tendsto (fun ε : ℝ => binR (-ε) - binR ε + (binR x + Real.log x - cR))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (binR x + Real.log x - cR)) := by
      have h0 : Continuous fun ε : ℝ => binR (-ε) - binR ε + (binR x + Real.log x - cR) := by
        exact ((hcont.comp continuous_neg).sub hcont).add_const _
      have h1 := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h1
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h] with ε hε
    have hε0 : 0 < ε := hε.1
    have hs : Set.Iic x \ Set.Ioo (-ε) ε = Set.Iic (-ε) ∪ Set.Icc ε x := by
      ext t
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioo, Set.mem_union, Set.mem_Icc, not_and, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt t (-ε) with h3 | h3
        · exact Or.inl h3
        · exact Or.inr ⟨h2 h3, h1⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨by linarith only [h1, hε0, h], fun h3 => absurd h3 (not_lt.2 h1)⟩
        · exact ⟨h2, fun _ => h1⟩
    have hcd : ContinuousOn (fun t : ℝ => Real.exp t / t) (Set.Icc ε x) := fun t ht =>
      (Real.continuous_exp.continuousAt.div continuousAt_id
        (hε0.trans_le ht.1).ne').continuousWithinAt
    have hdis : Disjoint (Set.Iic (-ε)) (Set.Icc ε x) :=
      Set.disjoint_left.2 fun t h1 h2 => by
        have h1' : t ≤ -ε := h1
        linarith only [h1', h2.1, hε0]
    have hftc : ∫ t in ε..x, Real.exp t / t = (binR x + Real.log x) - (binR ε + Real.log ε) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => binR t + Real.log t)
        (fun t ht => ?_) ?_
      · rw [Set.uIcc_of_le hε.2.le] at ht
        have ht0 : 0 < t := hε0.trans_le ht.1
        refine ((hasDerivAt_binR t).add (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
        rw [dslope_exp ht0.ne']; field_simp; ring
      · exact ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hε.2.le])
    rw [hs, setIntegral_union hdis measurableSet_Icc (intOn_neg hε0) hcd.integrableOn_Icc, int_neg,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε.2.le, hftc]
    have := cR_eq hε0
    linarith only [this]

theorem expintR_neg {x : ℝ} (hx : 0 < x) : expintR (-x) = -expintE1R x := by
  rw [expintR_eq (neg_ne_zero.2 hx.ne'), Real.log_neg_eq_log, ← cR_eq hx]; ring

theorem hasDerivAt_expintR {x : ℝ} (hx : 0 < x) : HasDerivAt expintR (Real.exp x / x) x := by
  have h := ((hasDerivAt_binR x).add (Real.hasDerivAt_log hx.ne')).sub_const cR
  have h2 : HasDerivAt expintR (dslope Real.exp 0 x + x⁻¹) x := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact expintR_eq (ne_of_gt hy)
  refine h2.congr_deriv ?_
  rw [dslope_exp hx.ne']; field_simp; ring

/-- `Ei(y) - Ei(x) ≥ 2.7·(y - x)`. -/
theorem expintR_sub_ge {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    2.7 * (y - x) ≤ expintR y - expintR x := by
  have hd : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => expintR t - 2.7 * t) (Real.exp t / t - 2.7) t := fun t ht => by
    exact ((hasDerivAt_expintR ht).sub ((hasDerivAt_id t).const_mul (2.7 : ℝ))).congr_deriv (by ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => ((hd t (hx.trans_le (interior_subset ht).1)).differentiableAt
      ).differentiableWithinAt) (fun t ht => by
        have ht0 : 0 < t := hx.trans_le (interior_subset ht).1
        rw [(hd t ht0).deriv, sub_nonneg, le_div_iff₀ ht0]
        have h1 := Real.add_one_le_exp (t - 1)
        rw [sub_add_cancel, Real.exp_sub] at h1
        have h7 : (2.7 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]
        rw [le_div_iff₀ (Real.exp_pos 1)] at h1
        have := mul_le_mul_of_nonneg_left h7 ht0.le
        linarith only [this, h1]) (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
  simp only at hm
  linarith only [hm]

/-! ## The series -/

/-- The coefficient `1/((k+1)(k+1)!)`. -/
def binC (k : ℕ) : ℚ := 1 / ((k + 1) * (k + 1).factorial)

/-- **The series**, on both sides of `0` (`σ = ±1`). -/
theorem abs_bin_sub_le {n : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {X ε : ℝ}
    (hε : X ^ n / (n + 1).factorial * Real.exp X ≤ ε) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) :
    |binR (σ * x) - ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * x) ^ (k + 1)| ≤ ε * x := by
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hd2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range n, (binC k : ℝ) * s ^ (k + 1))
      (∑ k ∈ Finset.range n, s ^ k / ((k + 1).factorial : ℝ)) s := by
    intro s
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine ((hasDerivAt_pow (k + 1) s).const_mul (binC k : ℝ)).congr_deriv ?_
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    unfold binC; push_cast; field_simp
  refine Mathri.Special.Shi.barrier
    (D := fun t => binR (σ * t) - ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * t) ^ (k + 1))
    (D' := fun t => (dslope Real.exp 0 (σ * t) -
      ∑ k ∈ Finset.range n, (σ * t) ^ k / ((k + 1).factorial : ℝ)) * σ)
    (B := fun t => ε * t) (B' := fun _ => ε) h0
    (fun t _ => ((hasDerivAt_binR (σ * t)).sub (hd2 (σ * t))).comp t (by
      simpa using (hasDerivAt_id t).const_mul σ))
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul ε) (fun t ht => ?_)
    (by simp [binR_zero])
  have ht0 : 0 < t := ht.1
  have hs0 : σ * t ≠ 0 := mul_ne_zero hσ0 ht0.ne'
  have habs : |σ * t| = t := by rw [abs_mul, hσ1, one_mul, abs_of_pos ht0]
  have h := abs_exp_sub_sum_le (σ * t) (n + 1)
  rw [habs, Finset.sum_range_succ'] at h
  rw [abs_mul, hσ1, mul_one, dslope_exp hs0]
  set s := σ * t
  have e : (Real.exp s - 1) / s - ∑ k ∈ Finset.range n, s ^ k / ((k + 1).factorial : ℝ) =
      (Real.exp s - (∑ k ∈ Finset.range n, s ^ (k + 1) / ((k + 1).factorial : ℝ) +
        s ^ 0 / (Nat.factorial 0 : ℝ))) / s := by
    have e1 : ∑ k ∈ Finset.range n, s ^ (k + 1) / ((k + 1).factorial : ℝ) =
        s * ∑ k ∈ Finset.range n, s ^ k / ((k + 1).factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [e1]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp; ring
  rw [e, abs_div, habs]
  refine le_trans ?_ hε
  have htX : t ≤ X := ht.2.le.trans hx
  rw [div_le_iff₀ ht0]
  refine h.trans ?_
  rw [pow_succ, mul_div_right_comm, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.2 htX) (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (ht0.le.trans htX) _) (by positivity))) ht0.le
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0.le htX _) (by positivity)

/-! ## Around the zero -/

/-- `p + (x - z)·4·p' - e^x/x`, times `x`, for `p` in `t = 4x - 3/2`, with `e` for `e^x`. -/
def zeroRes (p e : List ℚ) (z : ℚ) : List ℚ :=
  padd (pmul [3 / 8, 1 / 4] (padd p (pmul [4 * (3 / 8 - z), 1] (Mathri.Special.Dawson.dpoly p))))
    (psmul (-1) e)

/-- **Around the zero** `z`: `(x - z)·p(4x - 3/2)` on `[1/4, 1/2]`. -/
theorem zero_spec {p e : List ℚ} {z δ δe η : ℚ} (hδ : 0 ≤ δ)
    (hz : (1 : ℝ) / 4 ≤ z ∧ (z : ℝ) ≤ 1 / 2) (hz0 : |expintR z| ≤ η)
    (he : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 1 / 2 → |pv e (4 * x - 3 / 2) - Real.exp x| ≤ δe)
    (hr : pbnd (zeroRes p e z) (-(1 / 2)) (1 / 16) 16 + δe ≤ δ / 4) {x : ℝ}
    (h1 : 1 / 4 ≤ x) (h2 : x ≤ 1 / 2) :
    |(x - z) * pv p (4 * x - 3 / 2) - expintR x| ≤ δ * |x - z| + η := by
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  push_cast at hr'
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun x => (x - z) * pv p (4 * x - 3 / 2) - expintR x)
      (pv p (4 * t - 3 / 2) + (t - z) * (pv (Mathri.Special.Dawson.dpoly p) (4 * t - 3 / 2) * 4) -
        Real.exp t / t) t := by
    intro t ht
    have a1 : HasDerivAt (fun x : ℝ => 4 * x - 3 / 2) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (3 / 2)
    have a2 := (Mathri.Special.Dawson.hasDerivAt_dpoly p (4 * t - 3 / 2)).comp t a1
    have a3 := (((hasDerivAt_id t).sub_const (z : ℝ)).mul a2).sub (hasDerivAt_expintR ht)
    refine a3.congr_deriv ?_
    simp only [Function.comp_apply, id_eq, one_mul]
  have hb : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 1 / 2 →
      |pv p (4 * t - 3 / 2) + (t - z) * (pv (Mathri.Special.Dawson.dpoly p) (4 * t - 3 / 2) * 4) -
        Real.exp t / t| ≤ δ := by
    intro t t1 t2
    have ht0 : 0 < t := by linarith only [t1]
    have hq := abs_pv_le_pbnd (zeroRes p e z) (w := 1 / 16) (by norm_num) 16 (-(1 / 2))
      (s := 4 * t - 3 / 2) (by push_cast; linarith only [t1]) (by push_cast; linarith only [t2])
    have h3 := he t t1 t2
    have e1 : pv p (4 * t - 3 / 2) + (t - z) * (pv (Mathri.Special.Dawson.dpoly p) (4 * t - 3 / 2) * 4) -
        Real.exp t / t =
        (pv (zeroRes p e z) (4 * t - 3 / 2) + (pv e (4 * t - 3 / 2) - Real.exp t)) / t := by
      simp only [zeroRes, pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil]
      push_cast; field_simp; ring
    rw [e1, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    refine (abs_add_le _ _).trans ?_
    have hδ' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
    have := mul_le_mul_of_nonneg_left t1 hδ'
    linarith only [hq, h3, hr', this]
  have hstart : |((z : ℝ) - z) * pv p (4 * z - 3 / 2) - expintR z| ≤ (δ : ℝ) * 0 + η := by
    rw [sub_self, zero_mul, zero_sub, abs_neg, mul_zero, zero_add]; exact hz0
  rcases le_total (z : ℝ) x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    refine Mathri.Special.Shi.barrier (B := fun x => δ * (x - z) + η) (B' := fun _ => (δ : ℝ)) h
      (fun t ht => hd t (by linarith only [ht.1, hz.1]))
      (fun t _ => ((((hasDerivAt_id t).sub_const (z : ℝ)).const_mul (δ : ℝ)).add_const
        (η : ℝ)).congr_deriv (mul_one _))
      (fun t ht => hb t (by linarith only [ht.1, hz.1]) (by linarith only [ht.2, h2]))
      (by simpa using hstart)
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have hrev := Mathri.Special.Shi.barrier (a := -z) (b := -x) (neg_le_neg h)
      (D := fun s => (-s - z) * pv p (4 * -s - 3 / 2) - expintR (-s))
      (B := fun s => δ * (s + z) + η) (B' := fun _ => (δ : ℝ))
      (fun s hs => (hd (-s) (by linarith only [hs.2, h1])).comp s (hasDerivAt_neg s))
      (fun t _ => ((((hasDerivAt_id t).add_const (z : ℝ)).const_mul (δ : ℝ)).add_const
        (η : ℝ)).congr_deriv (mul_one _))
      (fun s hs => by
        rw [abs_mul, abs_neg, abs_one, mul_one]
        exact hb (-s) (by linarith only [hs.2, h1]) (by linarith only [hs.1, hz.2]))
      (by simpa using hstart)
    simp only [neg_neg] at hrev
    refine hrev.trans (le_of_eq ?_)
    ring

/-! ## Large `x` -/

/-- **Large `x`**, `12 ≤ x ≤ 96`. -/
theorem far_spec {p : List ℚ} {κ : ℚ} (hκ : 0 ≤ κ) {n : ℕ}
    (hr : pbnd (Mathri.Special.Shi.farRes p 1 (9 / 16)) (-(7 / 16)) (7 / (8 * n)) n ≤ 11 * κ) (hn : 0 < n)
    (h0 : |Real.exp 12 * pv p (7 / 16) / 12 - expintR 12| ≤ κ * (Real.exp 12 / 12)) {x : ℝ}
    (hx : 12 ≤ x) (hx2 : x ≤ 96) :
    |Real.exp x * pv p (12 / x - 9 / 16) / x - expintR x| ≤ κ * (Real.exp x / x) := by
  have hc : ((9 / 16 : ℚ) : ℝ) = 9 / 16 := by push_cast; rfl
  have hκ' : (0 : ℝ) ≤ κ := by exact_mod_cast hκ
  refine Mathri.Special.Shi.barrier (D := fun x => Real.exp x * pv p (12 / x - 9 / 16) / x - expintR x)
    (B := fun x => κ * (Real.exp x / x)) hx
    (fun t ht => HasDerivAt.sub (by
      have := Mathri.Special.Shi.hasDerivAt_far p 1 (9 / 16) (by linarith only [ht.1] : 0 < t)
      rwa [hc] at this) (hasDerivAt_expintR (by linarith only [ht.1])))
    (fun t ht => Mathri.Special.Shi.hasDerivAt_expDiv κ (by linarith only [ht.1])) (fun t ht => ?_) (by
      show |Real.exp 12 * pv p (12 / 12 - 9 / 16) / 12 - expintR 12| ≤ κ * (Real.exp 12 / 12)
      rw [show (12 : ℝ) / 12 - 9 / 16 = 7 / 16 by norm_num]; exact h0)
  have h12 : 12 < t := ht.1
  have ht0 : 0 < t := by linarith only [h12]
  have h96 : t ≤ 96 := ht.2.le.trans hx2
  have hEt : 0 < Real.exp t / t := div_pos (Real.exp_pos t) ht0
  have hw1 : 1 / 8 ≤ 12 / t := by rw [le_div_iff₀ ht0]; linarith only [h96]
  have hw2 : 12 / t ≤ 1 := by rw [div_le_iff₀ ht0]; linarith only [h12]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := abs_pv_le_pbnd (Mathri.Special.Shi.farRes p 1 (9 / 16)) (w := 7 / (8 * n)) (by positivity) n
    (-(7 / 16)) (s := 12 / t - 9 / 16) (by push_cast; linarith only [hw1]) (by
      have e : (n : ℝ) * ((7 / (8 * n) : ℚ) : ℝ) = 7 / 8 := by push_cast; field_simp
      rw [e]; push_cast; linarith only [hw2])
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  push_cast at hr' hb
  set R := pv (Mathri.Special.Shi.farRes p 1 (9 / 16)) (12 / t - 9 / 16)
  have h1t : 1 / t ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) h12.le
  have hk1 := mul_le_mul_of_nonneg_left h1t hκ'
  have e : Real.exp t / t * (R / 12 + ((1 : ℚ) : ℝ)) - Real.exp t / t =
      Real.exp t / t * (R / 12) := by push_cast; ring
  rw [e, abs_mul, abs_of_pos hEt]
  refine mul_le_mul_of_nonneg_left ?_ hEt.le
  obtain ⟨b1, b2⟩ := abs_le.1 (hb.trans hr')
  rw [abs_le]; constructor <;> linarith only [b1, b2, hk1]

end Mathri.Special.Expint
