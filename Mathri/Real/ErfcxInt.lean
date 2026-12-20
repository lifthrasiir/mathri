/-
The scaled complementary error function as an integral, and its Taylor coefficients.

* `erfcx_eq_integral`: `erfcx x = 2/√π·∫₀^∞ e^(-s²-2xs) ds`.
* `erfcxI c j = ∫₀^∞ s^j·e^(-s²-2cs) ds`, the moments, and the Taylor coefficients of `erfcx` at `c`,
  `erfcxA c j = 2/√π·(-2)^j/j!·erfcxI c j`, which satisfy (for `0 < c`) the recurrence of the
  differential equation `erfcx' = 2x·erfcx - 2/√π`: `erfcxA_zero`, `erfcxA_one`, `erfcxA_succ_succ`
  (`(j+2)·a_(j+2) = 2c·a_(j+1) + 2·a_j`), proved by integrating by parts.
* `integral_pow_mul_exp_neg_mul`: `∫₀^∞ s^j·e^(-bs) ds = j!/b^(j+1)`.
-/
module

public import FloatLib.Numerics.SpecialFunctions.Erfcx
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open Real MeasureTheory Filter Set FloatLib.Numerics
open scoped Topology

namespace Mathri.Real

/-- **`erfcx` as an integral.** -/
theorem erfcx_eq_integral (x : ℝ) :
    erfcx x = 2 / √π * ∫ s in Ioi (0 : ℝ), exp (-s ^ 2 - 2 * x * s) := by
  have hpi : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  set g : ℝ → ℝ := fun s => -(√π / 2) * exp (x ^ 2) * erfc (x + s) with hg
  have hd : ∀ s, HasDerivAt g (exp (-s ^ 2 - 2 * x * s)) s := by
    intro s
    have h1 : HasDerivAt (fun s => erfc (x + s)) (-(2 / √π * exp (-(x + s) ^ 2))) s := by
      have := (hasDerivAt_erf (x + s)).comp s ((hasDerivAt_id s).const_add x)
      simpa [erfc, Function.comp_def] using this.const_sub 1
    have h2 := h1.const_mul (-(√π / 2) * exp (x ^ 2))
    convert h2 using 1
    rw [show -s ^ 2 - 2 * x * s = x ^ 2 + -(x + s) ^ 2 by ring, Real.exp_add]
    field_simp
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => erfc (x + s)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_erf_atTop.comp (tendsto_atTop_add_const_left atTop x tendsto_id))
      simpa [erfc, Function.comp_def] using this
    have := h1.const_mul (-(√π / 2) * exp (x ^ 2))
    rw [mul_zero] at this
    exact this
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun s _ => hd s)
    (fun s _ => (exp_pos _).le) hlim
  rw [hI, hg]
  simp only [add_zero, erfcx]
  field_simp
  ring

/-! ## Integrals against `e^(-bs)` -/

theorem integrableOn_pow_mul_exp_neg_mul (j : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s ^ j * exp (-(b * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := j) (p := 1) (by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith) one_pos hb
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

theorem integral_pow_mul_exp_neg_mul (j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), s ^ j * exp (-(b * s)) = j.factorial / b ^ (j + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1) (by positivity) hb
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : ∫ s in Ioi (0 : ℝ), s ^ j * exp (-(b * s)) =
      ∫ s in Ioi (0 : ℝ), s ^ ((j : ℝ) + 1 - 1) * exp (-(b * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [e, h, one_div, Real.inv_rpow hb.le, show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  ring

/-! ## The moments -/

/-- The weight `s^j·e^(-s²-2cs)`. -/
noncomputable def erfcxW (c : ℝ) (j : ℕ) (s : ℝ) : ℝ := s ^ j * exp (-s ^ 2 - 2 * c * s)

/-- The moment `∫₀^∞ s^j·e^(-s²-2cs) ds`. -/
noncomputable def erfcxI (c : ℝ) (j : ℕ) : ℝ := ∫ s in Ioi (0 : ℝ), erfcxW c j s

theorem continuous_erfcxW (c : ℝ) (j : ℕ) : Continuous (erfcxW c j) := by
  unfold erfcxW; fun_prop

theorem integrableOn_erfcxW {c : ℝ} (hc : 0 < c) (j : ℕ) : IntegrableOn (erfcxW c j) (Ioi 0) := by
  refine (integrableOn_pow_mul_exp_neg_mul j (b := 2 * c) (by linarith)).mono'
    (continuous_erfcxW c j).aestronglyMeasurable.restrict ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  unfold erfcxW
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0 j), abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (pow_nonneg hs0 j)

private theorem tendsto_erfcxW {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    Tendsto (erfcxW c j) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact mul_nonneg (pow_nonneg hs j) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (pow_nonneg (by linarith) j)

private theorem hasDerivAt_exp_w (c s : ℝ) :
    HasDerivAt (fun s => exp (-s ^ 2 - 2 * c * s)) (exp (-s ^ 2 - 2 * c * s) * (-2 * s - 2 * c)) s := by
  have h : HasDerivAt (fun s : ℝ => -s ^ 2 - 2 * c * s) (-2 * s - 2 * c) s := by
    have := ((hasDerivAt_pow 2 s).fun_neg).fun_sub ((hasDerivAt_id' s).const_mul (2 * c))
    convert this using 1; norm_num
  exact h.exp

/-- `2·I₁ + 2c·I₀ = 1`. -/
theorem erfcxI_one {c : ℝ} (hc : 0 < c) : 2 * erfcxI c 1 + 2 * c * erfcxI c 0 = 1 := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (erfcxW c 0)
      (-(2 * erfcxW c 1 s) - 2 * c * erfcxW c 0 s) s := by
    intro s _
    have := hasDerivAt_exp_w c s
    unfold erfcxW
    simp only [pow_zero, one_mul, pow_one]
    convert this using 1; ring
  have ia : IntegrableOn (fun s => -(2 * erfcxW c 1 s)) (Ioi 0) :=
    ((integrableOn_erfcxW hc 1).const_mul 2).neg
  have ib : IntegrableOn (fun s => 2 * c * erfcxW c 0 s) (Ioi 0) :=
    (integrableOn_erfcxW hc 0).const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (ia.sub ib) (tendsto_erfcxW hc.le 0)
  rw [integral_sub ia ib, integral_neg, integral_const_mul, integral_const_mul] at h
  unfold erfcxI
  simp only [erfcxW, pow_zero, one_mul, pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, mul_zero, sub_zero, Real.exp_zero] at h ⊢
  linarith

/-- `(j+1)·I_j = 2·I_(j+2) + 2c·I_(j+1)`. -/
theorem erfcxI_succ_succ {c : ℝ} (hc : 0 < c) (j : ℕ) :
    (j + 1) * erfcxI c j = 2 * erfcxI c (j + 2) + 2 * c * erfcxI c (j + 1) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (erfcxW c (j + 1))
      ((j + 1) * erfcxW c j s - 2 * erfcxW c (j + 2) s - 2 * c * erfcxW c (j + 1) s) s := by
    intro s _
    have := (hasDerivAt_pow (j + 1) s).mul (hasDerivAt_exp_w c s)
    unfold erfcxW
    convert this using 1
    push_cast; ring
  have i0 := integrableOn_erfcxW hc j
  have i1 := integrableOn_erfcxW hc (j + 1)
  have i2 := integrableOn_erfcxW hc (j + 2)
  have ia : IntegrableOn (fun s => ((j : ℝ) + 1) * erfcxW c j s) (Ioi 0) := i0.const_mul _
  have ib : IntegrableOn (fun s => 2 * erfcxW c (j + 2) s) (Ioi 0) := i2.const_mul _
  have ic : IntegrableOn (fun s => 2 * c * erfcxW c (j + 1) s) (Ioi 0) := i1.const_mul _
  have iab : IntegrableOn (fun s => ((j : ℝ) + 1) * erfcxW c j s - 2 * erfcxW c (j + 2) s)
    (Ioi 0) := ia.sub ib
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (iab.sub ic) (tendsto_erfcxW hc.le (j + 1))
  rw [integral_sub iab ic, integral_sub ia ib, integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  simp only [erfcxW, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_mul, sub_zero] at h
  unfold erfcxI
  simp only [erfcxW] at h ⊢
  linarith

/-! ## The Taylor coefficients -/

/-- The Taylor coefficient `j` of `erfcx` at `c`: `2/√π·(-2)^j/j!·∫₀^∞ s^j·e^(-s²-2cs) ds`. -/
noncomputable def erfcxA (c : ℝ) (j : ℕ) : ℝ := 2 / √π * ((-2) ^ j / j.factorial) * erfcxI c j

theorem erfcxA_zero (c : ℝ) : erfcxA c 0 = erfcx c := by
  rw [erfcx_eq_integral, erfcxA, erfcxI]
  simp [erfcxW]

theorem erfcxA_one {c : ℝ} (hc : 0 < c) : erfcxA c 1 = 2 * c * erfcxA c 0 - 2 / √π := by
  have h := erfcxI_one hc
  unfold erfcxA
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_zero]
  linear_combination (-(2 / √π)) * h

theorem erfcxA_succ_succ {c : ℝ} (hc : 0 < c) (j : ℕ) :
    (j + 2) * erfcxA c (j + 2) = 2 * c * erfcxA c (j + 1) + 2 * erfcxA c j := by
  have h := erfcxI_succ_succ hc j
  unfold erfcxA
  rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  rw [show ((-2 : ℝ)) ^ (j + 2) = 4 * (-2) ^ j by ring, show ((-2 : ℝ)) ^ (j + 1) = -2 * (-2) ^ j by ring]
  field_simp
  linear_combination (-2 * ((j : ℝ) + 2)) * h

end Mathri.Real
