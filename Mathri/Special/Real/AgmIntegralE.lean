/-
The elliptic integral of the second kind by the arithmetic-geometric mean: for `a, b > 0`, with
`J(a, b) = ∫₀^{π/2} √(a²cos²θ + b²sin²θ) dθ` (`gaussJ`) and `I` that of the reciprocal,

    2·J((a + b)/2, √(ab)) = J(a, b) + ab·I(a, b)        (gaussJ_step)

by the substitution of `Mathri.Special.Real.AgmIntegral`. So the quotient `ρ = J/I` (`rhoR`) satisfies
`ρ(a, b) = 2·ρ((a + b)/2, √(ab)) - ab`, and the defect `v = (a² + b²)/4 - ρ/2` (`defR`)
`v(a, b) = ((a - b)/2)²/2 + 2·v((a + b)/2, √(ab))` (`defR_step`), a sum of nonnegative terms that
vanishes with `a - b` (`defR_bounds`). `E(k) = K(k)·(1 - k²/2 - 2·v(1, √(1 - k²)))` (`ellE_eq`).
-/
module

public import Mathri.Special.Real.AgmIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral

/-- `∫₀^{π/2} √(a²cos²θ + b²sin²θ) dθ`. -/
noncomputable def gaussJ (a b : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, √(gD a b θ)

variable {a b : ℝ}

private theorem gaussJ_half (a b : ℝ) : ∫ θ in (0 : ℝ)..π, √(gD a b θ) = 2 * gaussJ a b := by
  have c := (gD_continuous a b).sqrt
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (π / 2))
    (c.intervalIntegrable (π / 2) π)]
  have h : ∫ θ in (π / 2 : ℝ)..π, √(gD a b θ) = gaussJ a b := by
    have := integral_comp_sub_left (a := 0) (b := π / 2) (fun θ => √(gD a b θ)) π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at this
    rw [← this]
    unfold gaussJ
    congr 1; funext θ
    simp only [gD, cos_pi_sub, sin_pi_sub, neg_sq]
  rw [h]; unfold gaussJ; ring

/-- The derivative of `sin θ·cos θ/√D`. -/
private theorem aux_deriv (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    HasDerivAt (fun θ => sin θ * cos θ / √(gD a b θ))
      ((a ^ 2 * (cos θ ^ 2) ^ 2 - b ^ 2 * (sin θ ^ 2) ^ 2) / (gD a b θ * √(gD a b θ))) θ := by
  have hD := gD_pos ha hb θ
  have hs := Real.sqrt_pos.2 hD
  have hsq := Real.sq_sqrt hD.le
  have h1 : HasDerivAt (fun θ => sin θ * cos θ) (cos θ * cos θ + sin θ * -sin θ) θ :=
    (hasDerivAt_sin θ).mul (hasDerivAt_cos θ)
  have h2 : HasDerivAt (gD a b) (a ^ 2 * (2 * cos θ * -sin θ) + b ^ 2 * (2 * sin θ * cos θ)) θ := by
    have c := ((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)
    have s := ((hasDerivAt_sin θ).pow 2).const_mul (b ^ 2)
    refine (c.add s).congr_deriv ?_
    simp
  have h3 := h1.div (h2.sqrt hD.ne') hs.ne'
  refine h3.congr_deriv ?_
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [sin_sq_add_cos_sq θ]
  rw [hsq]
  have e : (cos θ * cos θ + sin θ * -sin θ) * √(gD a b θ) -
      sin θ * cos θ * ((a ^ 2 * (2 * cos θ * -sin θ) + b ^ 2 * (2 * sin θ * cos θ)) /
        (2 * √(gD a b θ))) =
      ((cos θ ^ 2 - sin θ ^ 2) * √(gD a b θ) ^ 2 +
        (a ^ 2 - b ^ 2) * (sin θ ^ 2 * cos θ ^ 2)) / √(gD a b θ) := by
    field_simp; ring
  rw [e, hsq, div_div, mul_comm (√(gD a b θ))]
  congr 1
  unfold gD; rw [hc]; ring

/-- **A step of the iteration on the integral of the second kind.** -/
theorem gaussJ_step (ha : 0 < a) (hb : 0 < b) :
    2 * gaussJ ((a + b) / 2) (√(a * b)) = gaussJ a b + a * b * gaussI a b := by
  have cD := gD_continuous a b
  have cs := cD.sqrt
  have ci := gD_inv_continuous ha hb
  have cN : Continuous fun θ => (a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ :=
    Continuous.div (by fun_prop) cD fun θ => (gD_pos ha hb θ).ne'
  have h := integral_comp_mul_deriv (a := 0) (b := π / 2) (f := landen a b)
    (fun θ _ => landen_deriv ha hb θ) cN.continuousOn (gD_continuous ((a + b) / 2) (√(a * b))).sqrt
  have e0 : landen a b 0 = 0 := by simp [landen]
  have e1 : landen a b (π / 2) = π := by simp [landen]; ring
  rw [e0, e1, gaussJ_half] at h
  have ch : Continuous fun θ => (a ^ 2 * (cos θ ^ 2) ^ 2 - b ^ 2 * (sin θ ^ 2) ^ 2) /
      (gD a b θ * √(gD a b θ)) :=
    Continuous.div (by fun_prop) (cD.mul cs) fun θ =>
      (mul_pos (gD_pos ha hb θ) (Real.sqrt_pos.2 (gD_pos ha hb θ))).ne'
  have hz := integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2)
    (fun θ _ => aux_deriv ha hb θ) (ch.intervalIntegrable 0 (π / 2))
  simp only [cos_pi_div_two, sin_zero, mul_zero, zero_mul, zero_div, sub_zero] at hz
  have e : ∀ θ : ℝ, ((fun θ => √(gD ((a + b) / 2) (√(a * b)) θ)) ∘ landen a b) θ *
      ((a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ) =
      √(gD a b θ) + a * b * (√(gD a b θ))⁻¹ + (b ^ 2 - a ^ 2) / 2 *
        ((a ^ 2 * (cos θ ^ 2) ^ 2 - b ^ 2 * (sin θ ^ 2) ^ 2) / (gD a b θ * √(gD a b θ))) := by
    intro θ
    have hD := gD_pos ha hb θ
    have hs := Real.sqrt_pos.2 hD
    have hsq := Real.sq_sqrt hD.le
    have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [sin_sq_add_cos_sq θ]
    simp only [Function.comp]
    rw [landen_gD ha hb]
    have k1 : (a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) = gD a b θ + a * b := by
      unfold gD; rw [hc]; ring
    have k2 : (b ^ 2 - a ^ 2) * (a ^ 2 * (cos θ ^ 2) ^ 2 - b ^ 2 * (sin θ ^ 2) ^ 2) =
        a ^ 2 * b ^ 2 - gD a b θ ^ 2 := by
      unfold gD; rw [hc]; ring
    have k3 : (a + b) / 2 * (a * cos θ ^ 2 + b * sin θ ^ 2) = (gD a b θ + a * b) / 2 := by
      rw [← k1]; ring
    rw [k1, k3, show (b ^ 2 - a ^ 2) / 2 * ((a ^ 2 * (cos θ ^ 2) ^ 2 - b ^ 2 * (sin θ ^ 2) ^ 2) /
      (gD a b θ * √(gD a b θ))) = (b ^ 2 - a ^ 2) * (a ^ 2 * (cos θ ^ 2) ^ 2 -
      b ^ 2 * (sin θ ^ 2) ^ 2) / (2 * (gD a b θ * √(gD a b θ))) by ring, k2]
    rw [← hsq]
    have hs' : √(√(gD a b θ) ^ 2) = √(gD a b θ) := by rw [hsq]
    rw [hs']
    generalize √(gD a b θ) = s at hs ⊢
    field_simp
    ring
  simp only [e] at h
  rw [integral_add ((show Continuous fun θ =>
      √(gD a b θ) + a * b * (√(gD a b θ))⁻¹ from cs.add (ci.const_mul (a * b))).intervalIntegrable
      0 (π / 2))
    ((ch.const_mul _).intervalIntegrable 0 (π / 2)),
    integral_add (cs.intervalIntegrable 0 (π / 2))
    ((ci.const_mul (a * b)).intervalIntegrable 0 (π / 2)), integral_const_mul,
    integral_const_mul, hz, mul_zero, add_zero] at h
  exact h.symm

theorem gaussJ_mono {a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ a') (h2 : b ≤ b') :
    gaussJ a b ≤ gaussJ a' b' := by
  refine integral_mono_on (by positivity) ((gD_continuous a b).sqrt.intervalIntegrable _ _)
    ((gD_continuous a' b').sqrt.intervalIntegrable _ _) fun θ _ => Real.sqrt_le_sqrt ?_
  unfold gD
  have k1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h1 2) (sq_nonneg (cos θ))
  have k2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h2 2) (sq_nonneg (sin θ))
  linarith only [k1, k2]

theorem gaussJ_mul {k : ℝ} (hk : 0 ≤ k) : gaussJ (k * a) (k * b) = k * gaussJ a b := by
  unfold gaussJ
  rw [← integral_const_mul]
  congr 1; funext θ
  rw [show gD (k * a) (k * b) θ = k ^ 2 * gD a b θ by unfold gD; ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

/-- `J/I`. -/
noncomputable def rhoR (a b : ℝ) : ℝ := gaussJ a b * (2 * agmR a b / π)

theorem rhoR_mul_I (ha : 0 < a) (hb : 0 < b) : rhoR a b * gaussI a b = gaussJ a b := by
  have := agmR_pos ha hb
  have hp := Real.pi_pos
  rw [gaussI_eq ha hb]; unfold rhoR; field_simp

theorem gaussI_pos (ha : 0 < a) (hb : 0 < b) : 0 < gaussI a b := by
  have := agmR_pos ha hb
  rw [gaussI_eq ha hb]; positivity

theorem rhoR_step (ha : 0 < a) (hb : 0 < b) :
    rhoR a b = 2 * rhoR ((a + b) / 2) (√(a * b)) - a * b := by
  have ha' : 0 < (a + b) / 2 := by positivity
  have hb' : 0 < √(a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have h := gaussJ_step ha hb
  rw [← rhoR_mul_I ha hb, ← rhoR_mul_I ha' hb', gaussI_step ha hb] at h
  have hI := gaussI_pos ha hb
  refine mul_right_cancel₀ hI.ne' ?_
  linarith only [h]

/-- `ρ` between the squares. -/
theorem rhoR_bounds {m M : ℝ} (hm : 0 < m) (h1 : m ≤ a) (h2 : m ≤ b) (h3 : a ≤ M) (h4 : b ≤ M) :
    m ^ 2 ≤ rhoR a b ∧ rhoR a b ≤ M ^ 2 := by
  have ha := hm.trans_le h1
  have hb := hm.trans_le h2
  have hM := ha.trans_le h3
  have hI := gaussI_pos ha hb
  have ci := gD_inv_continuous ha hb
  have cs := (gD_continuous a b).sqrt
  have b1 : ∀ θ, m ^ 2 ≤ gD a b θ ∧ gD a b θ ≤ M ^ 2 := fun θ => by
    have t := sin_sq_add_cos_sq θ
    have k1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h1 2) (sq_nonneg (cos θ))
    have k2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h2 2) (sq_nonneg (sin θ))
    have k3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le h3 2) (sq_nonneg (cos θ))
    have k4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h4 2) (sq_nonneg (sin θ))
    have e : ∀ z : ℝ, z ^ 2 = z ^ 2 * cos θ ^ 2 + z ^ 2 * sin θ ^ 2 := fun z => by
      rw [← mul_add, add_comm, t, mul_one]
    rw [e m, e M]; unfold gD
    constructor
    · linarith only [k1, k2]
    · linarith only [k3, k4]
  have e : ∀ θ, √(gD a b θ) = gD a b θ * (√(gD a b θ))⁻¹ := fun θ => by
    have hs := Real.sqrt_pos.2 (gD_pos ha hb θ)
    rw [eq_mul_inv_iff_mul_eq₀ hs.ne', Real.mul_self_sqrt (gD_pos ha hb θ).le]
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ hI
    rw [rhoR_mul_I ha hb]; unfold gaussI gaussJ
    rw [← integral_const_mul]
    refine integral_mono_on hp ((ci.const_mul _).intervalIntegrable _ _) (cs.intervalIntegrable _ _)
      fun θ _ => ?_
    exact (mul_le_mul_of_nonneg_right (b1 θ).1 (inv_nonneg.2 (Real.sqrt_nonneg _))).trans (e θ).symm.le
  · refine le_of_mul_le_mul_right ?_ hI
    rw [rhoR_mul_I ha hb]; unfold gaussI gaussJ
    rw [← integral_const_mul]
    refine integral_mono_on hp (cs.intervalIntegrable _ _) ((ci.const_mul _).intervalIntegrable _ _)
      fun θ _ => ?_
    exact (e θ).le.trans (mul_le_mul_of_nonneg_right (b1 θ).2 (inv_nonneg.2 (Real.sqrt_nonneg _)))

/-- A relative change `δ` of both arguments changes `ρ` by at most `3δ`. -/
theorem rhoR_perturb {x y δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (h1 : |x - a| ≤ δ * a) (h2 : |y - b| ≤ δ * b) : |rhoR x y - rhoR a b| ≤ 3 * δ * rhoR a b := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  have d0 : 0 ≤ 1 - δ := by linarith only [hδ1]
  have d1 : 0 ≤ 1 + δ := by linarith only [hδ]
  have qa := mul_le_mul_of_nonneg_right hδ1 ha.le
  have qb := mul_le_mul_of_nonneg_right hδ1 hb.le
  have ju := gaussJ_mono (a := x) (b := y) (a' := (1 + δ) * a) (b' := (1 + δ) * b)
    (by linarith only [a1, qa, ha]) (by linarith only [a3, qb, hb]) (by linarith only [a2])
    (by linarith only [a4])
  have jl := gaussJ_mono (a := (1 - δ) * a) (b := (1 - δ) * b) (a' := x) (b' := y)
    (mul_nonneg d0 ha.le) (mul_nonneg d0 hb.le) (by linarith only [a1]) (by linarith only [a3])
  rw [gaussJ_mul d1] at ju
  rw [gaussJ_mul d0] at jl
  have hp := Real.pi_pos
  have f := agmR_perturb hδ (by linarith only [hδ1]) h1 h2
  obtain ⟨f1, f2⟩ := abs_le.1 f
  have F0 := agmR_pos ha hb
  have J0 : 0 ≤ gaussJ a b := by
    rw [← rhoR_mul_I ha hb]
    exact mul_nonneg ((sq_nonneg _).trans (rhoR_bounds (lt_min ha hb) (min_le_left _ _)
      (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)).1) (gaussI_pos ha hb).le
  have e : ∀ u v : ℝ, rhoR u v = gaussJ u v * agmR u v * (2 / π) := fun u v => by
    unfold rhoR; ring
  have c0 : 0 ≤ 2 / π := by positivity
  have F1 : 0 ≤ agmR x y := NNReal.coe_nonneg _
  have P0 := mul_nonneg J0 F0.le
  have hdd : δ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith only [hδ1]) hδ
  have dp := mul_le_mul_of_nonneg_right hdd P0
  have dq := mul_nonneg (mul_nonneg hδ hδ) P0
  have dr := mul_nonneg hδ P0
  have up := mul_le_mul ju (show agmR x y ≤ (1 + δ) * agmR a b by linarith only [f2]) F1
    (mul_nonneg d1 J0)
  have lo := mul_le_mul jl (show (1 - δ) * agmR a b ≤ agmR x y by linarith only [f1])
    (mul_nonneg d0 F0.le) ((mul_nonneg d0 J0).trans jl)
  have k : |gaussJ x y * agmR x y - gaussJ a b * agmR a b| ≤ 3 * δ * (gaussJ a b * agmR a b) := by
    rw [abs_le]; constructor <;> linarith only [up, lo, dp, dq, dr]
  rw [e, e, ← sub_mul, abs_mul, abs_of_nonneg c0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right k c0

/-- The defect of `ρ` from the mean of the squares, halved. -/
noncomputable def defR (a b : ℝ) : ℝ := (a ^ 2 + b ^ 2) / 4 - rhoR a b / 2

theorem defR_step (ha : 0 < a) (hb : 0 < b) :
    defR a b = ((a - b) / 2) ^ 2 / 2 + 2 * defR ((a + b) / 2) (√(a * b)) := by
  unfold defR
  rw [rhoR_step ha hb, Real.sq_sqrt (mul_pos ha hb).le]; ring

theorem defR_bounds (ha : 0 < a) (hb : 0 < b) : 0 ≤ defR a b ∧ defR a b ≤ (a - b) ^ 2 / 4 := by
  have ha' : 0 < (a + b) / 2 := by positivity
  have hb' : 0 < √(a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have gm : √(a * b) ≤ (a + b) / 2 := Real.sqrt_le_iff.2 ⟨ha'.le, by
    have := sq_nonneg (a - b); linarith only [this]⟩
  obtain ⟨h1, h2⟩ := rhoR_bounds hb' gm le_rfl le_rfl gm
  rw [Real.sq_sqrt (mul_pos ha hb).le] at h1
  unfold defR
  rw [rhoR_step ha hb]
  constructor <;> linarith only [h1, h2]

/-- A relative change `δ` of two arguments of at most about `1` moves the defect by at most
`2.6δ`. -/
theorem defR_perturb {x y δ : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1 + 1 / 2 ^ 20)
    (hb1 : b ≤ 1 + 1 / 2 ^ 20) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2 ^ 20)
    (h1 : |x - a| ≤ δ * a) (h2 : |y - b| ≤ δ * b) : |defR x y - defR a b| ≤ 26 / 10 * δ := by
  have r := rhoR_perturb ha hb hδ (by linarith only [hδ1]) h1 h2
  have M : ∀ {z : ℝ}, 0 < z → z ≤ 1 + 1 / 2 ^ 20 → z ^ 2 ≤ 1 + 1 / 2 ^ 18 := fun h0 h => by
    refine (pow_le_pow_left₀ h0.le h 2).trans ?_; norm_num
  have R := (rhoR_bounds (lt_min ha hb) (min_le_left _ _) (min_le_right _ _) ha1 hb1).2
  have R' : rhoR a b ≤ 1 + 1 / 2 ^ 18 := R.trans (by norm_num)
  have sq : ∀ {z w : ℝ}, 0 < z → z ≤ 1 + 1 / 2 ^ 20 → |w - z| ≤ δ * z →
      |w ^ 2 - z ^ 2| ≤ (2 + 1 / 2 ^ 15) * δ := by
    intro z w h0 hz h
    rw [show w ^ 2 - z ^ 2 = (w - z) * (w - z + 2 * z) by ring, abs_mul]
    have k1 := abs_add_le (w - z) (2 * z)
    rw [abs_of_pos (by linarith only [h0] : 0 < 2 * z)] at k1
    have k2 := mul_le_mul_of_nonneg_right hδ1 h0.le
    have k3 : |w - z| ≤ δ * (1 + 1 / 2 ^ 20) := h.trans (mul_le_mul_of_nonneg_left hz hδ)
    have k4 : |w - z + 2 * z| ≤ 2 + 1 / 2 ^ 17 := by linarith only [k1, k2, h, hz]
    refine (mul_le_mul k3 k4 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [hδ]
  have s1 := sq ha ha1 h1
  have s2 := sq hb hb1 h2
  have k := mul_le_mul_of_nonneg_left R' (show 0 ≤ 3 * δ by positivity)
  unfold defR
  rw [show (x ^ 2 + y ^ 2) / 4 - rhoR x y / 2 - ((a ^ 2 + b ^ 2) / 4 - rhoR a b / 2) =
    (x ^ 2 - a ^ 2) / 4 + (y ^ 2 - b ^ 2) / 4 - (rhoR x y - rhoR a b) / 2 by ring]
  obtain ⟨p1, p2⟩ := abs_le.1 s1
  obtain ⟨p3, p4⟩ := abs_le.1 s2
  obtain ⟨p5, p6⟩ := abs_le.1 r
  rw [abs_le]; constructor <;> linarith only [p1, p2, p3, p4, p5, p6, k, hδ]

/-- The complete elliptic integral of the second kind of the modulus `k`. -/
noncomputable def ellE (k : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, √(1 - k ^ 2 * sin θ ^ 2)

/-- `E(k) = K(k)·(1 - k²/2 - 2v)` for `|k| < 1`; and `E(k) ≥ 1`. -/
theorem ellE_eq {k : ℝ} (hk : |k| < 1) :
    ellE k = ellK k * (1 - (k ^ 2 / 2 + 2 * defR 1 (√(1 - k ^ 2)))) ∧ 1 ≤ ellE k := by
  have h : 0 < 1 - k ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one k).2 hk; linarith only [this]
  have hs := Real.sqrt_pos.2 h
  have eD : ∀ θ, 1 - k ^ 2 * sin θ ^ 2 = gD 1 (√(1 - k ^ 2)) θ := fun θ => by
    unfold gD
    rw [Real.sq_sqrt h.le]
    have := sin_sq_add_cos_sq θ
    linear_combination -this
  have eK : ellK k = gaussI 1 (√(1 - k ^ 2)) := by
    unfold ellK gaussI; simp only [eD]
  have eE : ellE k = gaussJ 1 (√(1 - k ^ 2)) := by
    unfold ellE gaussJ; simp only [eD]
  constructor
  · rw [eE, eK, ← rhoR_mul_I one_pos hs, mul_comm]
    congr 1
    unfold defR; rw [Real.sq_sqrt h.le]; ring
  · rw [eE]
    have i : ∫ θ in (0 : ℝ)..π / 2, cos θ = 1 := by rw [integral_cos]; simp
    refine i.symm.le.trans ?_
    unfold gaussJ
    refine integral_mono_on (by positivity) (continuous_cos.intervalIntegrable _ _)
      ((gD_continuous _ _).sqrt.intervalIntegrable _ _) fun θ _ => ?_
    refine Real.le_sqrt_of_sq_le ?_
    unfold gD
    have := mul_nonneg (sq_nonneg (√(1 - k ^ 2))) (sq_nonneg (sin θ))
    linarith only [this]

/-- Lower bounds of a step: the integral at arguments of at least `m`, `n` is at most one at
arguments of at least `m/2` and `g`, `g² ≤ mn`. -/
private theorem step_low {m n g : ℝ} (hm : 0 < m) (hn : 0 < n) (h : g ^ 2 ≤ m * n)
    (ha : m ≤ a) (hb : n ≤ b) :
    m / 2 ≤ (a + b) / 2 ∧ g ≤ √(a * b) ∧ gaussI a b = gaussI ((a + b) / 2) (√(a * b)) :=
  ⟨by linarith only [ha, hb, hn],
    Real.le_sqrt_of_sq_le (h.trans (mul_le_mul ha hb hn.le (hm.le.trans ha))),
    (gaussI_step (hm.trans_le ha) (hn.trans_le hb)).symm⟩

/-- `K(k) ≤ 26` where `√(1 - k²) ≥ 2^-27`: after four steps both arguments are at least `1/16`. -/
theorem ellK_le {k : ℝ} (hk : |k| < 1) (h : 1 / 2 ^ 27 ≤ √(1 - k ^ 2)) : ellK k ≤ 26 := by
  have hs : 0 < √(1 - k ^ 2) := lt_of_lt_of_le (by positivity) h
  have eK : ellK k = gaussI 1 (√(1 - k ^ 2)) := by rw [ellK_eq hk, gaussI_eq one_pos hs]
  obtain ⟨a1, b1, e1⟩ := step_low (m := 1) (n := 1 / 2 ^ 27) (g := 1 / 2 ^ 14) (by norm_num)
    (by norm_num) (by norm_num) le_rfl h
  obtain ⟨a2, b2, e2⟩ := step_low (g := 1 / 2 ^ 8) (by norm_num) (by norm_num)
    (by norm_num) a1 b1
  obtain ⟨a3, b3, e3⟩ := step_low (g := 1 / 2 ^ 5) (by norm_num) (by norm_num)
    (by norm_num) a2 b2
  obtain ⟨a4, b4, e4⟩ := step_low (g := 1 / 2 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) a3 b3
  rw [eK, e1, e2, e3, e4]
  refine (gaussI_bounds (m := 1 / 2 ^ 4) (by norm_num) (by linarith only [a4]) b4 (le_max_left _ _)
    (le_max_right _ _)).2.trans ?_
  have := Real.pi_lt_d2
  rw [show ((1 : ℝ) / 2 ^ 4)⁻¹ = 16 by norm_num]
  linarith only [this]

end Mathri.Real
