/-
**Gauss's theorem**: `∫₀^{π/2} dθ/√(a²cos²θ + b²sin²θ) = π/(2·agm(a, b))` for `a, b > 0`
(`gaussI_eq`). The substitution `φ = 2θ - arctan((a - b)·sin θ·cos θ/(a cos²θ + b sin²θ))`
(Landen's `tan(φ - θ) = (b/a)·tan θ`, without a pole) carries the integral of `((a + b)/2, √(ab))` on
`[0, π]` to twice that of `(a, b)` on `[0, π/2]` (`gaussI_step`); along the iteration the integral is
constant and squeezed to that of a constant.
-/
module

public import Mathri.Real.Agm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral

/-- `a²cos²θ + b²sin²θ`. -/
noncomputable def gD (a b θ : ℝ) : ℝ := a ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2

/-- `∫₀^{π/2} dθ/√(a²cos²θ + b²sin²θ)`. -/
noncomputable def gaussI (a b : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, (√(gD a b θ))⁻¹

theorem gD_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) : 0 < gD a b θ := by
  unfold gD
  by_cases h : cos θ = 0
  · have := sin_sq_add_cos_sq θ
    rw [h] at this ⊢
    have h1 : sin θ ^ 2 = 1 := by linarith only [this]
    rw [h1]; positivity
  · positivity

private theorem gN_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    0 < a * cos θ ^ 2 + b * sin θ ^ 2 := by
  have := gD_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb) θ
  unfold gD at this
  rwa [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at this

theorem gD_continuous (a b : ℝ) : Continuous (gD a b) := by unfold gD; fun_prop

/-- The integrand is continuous. -/
theorem gD_inv_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous fun θ => (√(gD a b θ))⁻¹ :=
  (gD_continuous a b).sqrt.inv₀ fun θ => (Real.sqrt_pos.2 (gD_pos ha hb θ)).ne'

/-- The substitution. -/
noncomputable def landen (a b θ : ℝ) : ℝ :=
  2 * θ - arctan ((a - b) * (sin θ * cos θ) / (a * cos θ ^ 2 + b * sin θ ^ 2))

variable {a b : ℝ}

private theorem one_add_q (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    1 + ((a - b) * (sin θ * cos θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) ^ 2 =
      gD a b θ / (a * cos θ ^ 2 + b * sin θ ^ 2) ^ 2 := by
  have hN := (gN_pos ha hb θ).ne'
  have h := sin_sq_add_cos_sq θ
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hN), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  unfold gD
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [h]
  have e : ((a - b) * (sin θ * cos θ)) ^ 2 = (a - b) ^ 2 * (sin θ ^ 2 * cos θ ^ 2) := by ring
  rw [e, hc]; ring

/-- The derivative of the substitution. -/
theorem landen_deriv (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    HasDerivAt (landen a b) ((a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ) θ := by
  have hN := gN_pos ha hb θ
  have hD := gD_pos ha hb θ
  have h1 : HasDerivAt (fun θ => (a - b) * (sin θ * cos θ))
      ((a - b) * (cos θ * cos θ + sin θ * -sin θ)) θ :=
    ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).const_mul _
  have h2 : HasDerivAt (fun θ => a * cos θ ^ 2 + b * sin θ ^ 2)
      (a * (2 * cos θ * -sin θ) + b * (2 * sin θ * cos θ)) θ := by
    have c := ((hasDerivAt_cos θ).pow 2).const_mul a
    have s := ((hasDerivAt_sin θ).pow 2).const_mul b
    convert c.add s using 1; simp
  have h3 := (h1.div h2 hN.ne').arctan
  have h4 := ((hasDerivAt_id θ).const_mul 2).sub h3
  have h5 : HasDerivAt (landen a b) _ θ := h4
  refine h5.congr_deriv ?_
  simp only [Pi.div_apply]
  rw [one_add_q ha hb]
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [sin_sq_add_cos_sq θ]
  have e1 : (a - b) * (cos θ * cos θ + sin θ * -sin θ) * (a * cos θ ^ 2 + b * sin θ ^ 2) -
      (a - b) * (sin θ * cos θ) * (a * (2 * cos θ * -sin θ) + b * (2 * sin θ * cos θ)) =
      (a - b) * (a * cos θ ^ 2 - b * sin θ ^ 2) := by
    have : (a - b) * (cos θ * cos θ + sin θ * -sin θ) * (a * cos θ ^ 2 + b * sin θ ^ 2) -
      (a - b) * (sin θ * cos θ) * (a * (2 * cos θ * -sin θ) + b * (2 * sin θ * cos θ)) =
      (a - b) * ((cos θ ^ 2 - sin θ ^ 2) * (a * cos θ ^ 2 + b * sin θ ^ 2) +
        2 * (a - b) * (sin θ ^ 2 * cos θ ^ 2)) := by ring
    rw [this, hc]; ring
  rw [e1]
  have e2 : (a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) =
      2 * gD a b θ - (a - b) * (a * cos θ ^ 2 - b * sin θ ^ 2) := by
    unfold gD; rw [hc]; ring
  rw [e2]
  field_simp

/-- The integrand of the next pair at the substitution. -/
theorem landen_gD (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    √(gD ((a + b) / 2) (√(a * b)) (landen a b θ)) =
      (a + b) / 2 * (a * cos θ ^ 2 + b * sin θ ^ 2) / √(gD a b θ) := by
  have hN := gN_pos ha hb θ
  have hD := gD_pos ha hb θ
  have hs := Real.sqrt_pos.2 hD
  have hsq := Real.sq_sqrt hD.le
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith only [sin_sq_add_cos_sq θ]
  have r : √(1 + ((a - b) * (sin θ * cos θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) ^ 2) =
      √(gD a b θ) / (a * cos θ ^ 2 + b * sin θ ^ 2) := by
    rw [one_add_q ha hb, Real.sqrt_div hD.le, Real.sqrt_sq hN.le]
  have c1 : 1 / (√(gD a b θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) =
      (a * cos θ ^ 2 + b * sin θ ^ 2) / √(gD a b θ) := one_div_div _ _
  have c2 : (a - b) * (sin θ * cos θ) / (a * cos θ ^ 2 + b * sin θ ^ 2) /
      (√(gD a b θ) / (a * cos θ ^ 2 + b * sin θ ^ 2)) =
      (a - b) * (sin θ * cos θ) / √(gD a b θ) := div_div_div_cancel_right₀ hN.ne' _ _
  have cf : cos (landen a b θ) = (a * cos θ ^ 2 - b * sin θ ^ 2) / √(gD a b θ) := by
    unfold landen
    rw [cos_sub, cos_arctan, sin_arctan, r, c1, c2, cos_two_mul, sin_two_mul, mul_div_assoc', mul_div_assoc', ← add_div]
    congr 1
    rw [show 2 * sin θ * cos θ * ((a - b) * (sin θ * cos θ)) = 2 * (a - b) * (sin θ ^ 2 * cos θ ^ 2) by ring, hc]
    ring
  have sf : sin (landen a b θ) = (a + b) * (sin θ * cos θ) / √(gD a b θ) := by
    unfold landen
    rw [sin_sub, cos_arctan, sin_arctan, r, c1, c2, cos_two_mul, sin_two_mul, mul_div_assoc', mul_div_assoc', ← sub_div]
    congr 1
    rw [show 2 * sin θ * cos θ * (a * cos θ ^ 2 + b * sin θ ^ 2) -
      (2 * cos θ ^ 2 - 1) * ((a - b) * (sin θ * cos θ)) = sin θ * cos θ * (2 * (a * cos θ ^ 2 + b * sin θ ^ 2) -
      (2 * cos θ ^ 2 - 1) * (a - b)) by ring, hc]
    ring
  rw [← Real.sqrt_sq (show 0 ≤ (a + b) / 2 * (a * cos θ ^ 2 + b * sin θ ^ 2) / √(gD a b θ) by
    positivity)]
  congr 1
  rw [show gD ((a + b) / 2) (√(a * b)) (landen a b θ) = ((a + b) / 2) ^ 2 * cos (landen a b θ) ^ 2 +
    √(a * b) ^ 2 * sin (landen a b θ) ^ 2 from rfl, cf, sf, Real.sq_sqrt (mul_pos ha hb).le]
  simp only [div_pow, mul_pow]
  rw [hc]; ring

private theorem gauss_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..π, (√(gD a b θ))⁻¹ = 2 * gaussI a b := by
  have c := gD_inv_continuous ha hb
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (π / 2))
    (c.intervalIntegrable (π / 2) π)]
  have h : ∫ θ in (π / 2 : ℝ)..π, (√(gD a b θ))⁻¹ = gaussI a b := by
    have := integral_comp_sub_left (a := 0) (b := π / 2) (fun θ => (√(gD a b θ))⁻¹) π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at this
    rw [← this]
    unfold gaussI
    congr 1; funext θ
    simp only [gD, cos_pi_sub, sin_pi_sub, neg_sq]
  rw [h]; unfold gaussI; ring

/-- **A step of the iteration keeps the integral.** -/
theorem gaussI_step (ha : 0 < a) (hb : 0 < b) :
    gaussI ((a + b) / 2) (√(a * b)) = gaussI a b := by
  have ha' : 0 < (a + b) / 2 := by positivity
  have hb' : 0 < √(a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have cN : Continuous fun θ => (a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ :=
    Continuous.div (by fun_prop) (gD_continuous a b) fun θ => (gD_pos ha hb θ).ne'
  have h := integral_comp_mul_deriv (a := 0) (b := π / 2) (f := landen a b)
    (fun θ _ => landen_deriv ha hb θ) cN.continuousOn (gD_inv_continuous ha' hb')
  have e0 : landen a b 0 = 0 := by simp [landen]
  have e1 : landen a b (π / 2) = π := by simp [landen]; ring
  rw [e0, e1, gauss_half _ _ ha' hb'] at h
  have e : ∀ θ : ℝ, ((fun θ => (√(gD ((a + b) / 2) (√(a * b)) θ))⁻¹) ∘ landen a b) θ *
      ((a + b) * (a * cos θ ^ 2 + b * sin θ ^ 2) / gD a b θ) = 2 * (√(gD a b θ))⁻¹ := by
    intro θ
    have hN := gN_pos ha hb θ
    have hD := gD_pos ha hb θ
    have hs := Real.sqrt_pos.2 hD
    have hsq := Real.sq_sqrt hD.le
    simp only [Function.comp]
    rw [landen_gD ha hb]
    nth_rewrite 2 [← hsq]
    have hab : 0 < a + b := by positivity
    field_simp
  simp only [e] at h
  rw [integral_const_mul] at h
  unfold gaussI at h ⊢
  linarith only [h]

/-- The integral between those of the constants. -/
theorem gaussI_bounds {m M : ℝ} (hm : 0 < m) (h1 : m ≤ a) (h2 : m ≤ b) (h3 : a ≤ M) (h4 : b ≤ M) :
    π / 2 * M⁻¹ ≤ gaussI a b ∧ gaussI a b ≤ π / 2 * m⁻¹ := by
  have ha := hm.trans_le h1
  have hb := hm.trans_le h2
  have hM := ha.trans_le h3
  have c := (gD_inv_continuous ha hb).intervalIntegrable 0 (π / 2) (μ := MeasureTheory.volume)
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have b1 : ∀ θ, m ≤ √(gD a b θ) ∧ √(gD a b θ) ≤ M := fun θ => by
    have t := sin_sq_add_cos_sq θ
    have a1 : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hm.le h1 2
    have a2 : m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hm.le h2 2
    have a3 : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha.le h3 2
    have a4 : b ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb.le h4 2
    have k1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (cos θ))
    have k2 := mul_le_mul_of_nonneg_right a2 (sq_nonneg (sin θ))
    have k3 := mul_le_mul_of_nonneg_right a3 (sq_nonneg (cos θ))
    have k4 := mul_le_mul_of_nonneg_right a4 (sq_nonneg (sin θ))
    have e : ∀ z : ℝ, z ^ 2 = z ^ 2 * cos θ ^ 2 + z ^ 2 * sin θ ^ 2 := fun z => by
      rw [← mul_add, add_comm, t, mul_one]
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      rw [e m]; unfold gD; linarith only [k1, k2]
    · refine Real.sqrt_le_iff.2 ⟨hM.le, ?_⟩
      rw [e M]; unfold gD; linarith only [k3, k4]
  constructor
  · have := integral_mono_on hp (intervalIntegrable_const (c := M⁻¹)) c fun θ _ =>
      inv_anti₀ (hm.trans_le (b1 θ).1) (b1 θ).2
    rw [integral_const, sub_zero, smul_eq_mul] at this; exact this
  · have := integral_mono_on hp c (intervalIntegrable_const (c := m⁻¹)) fun θ _ =>
      inv_anti₀ hm (b1 θ).1
    rw [integral_const, sub_zero, smul_eq_mul] at this; exact this

theorem agmR_pos (ha : 0 < a) (hb : 0 < b) : 0 < agmR a b :=
  (lt_min ha hb).trans_le (min_le_agmR ha.le hb.le)

/-- `n` steps on reals. -/
noncomputable def stepN (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => (((stepN a b n).1 + (stepN a b n).2) / 2, √((stepN a b n).1 * (stepN a b n).2))

/-- What the iteration keeps, and the gap it halves. -/
theorem stepN_spec (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < (stepN a b n).1 ∧ 0 < (stepN a b n).2 ∧
      gaussI (stepN a b n).1 (stepN a b n).2 = gaussI a b ∧
      agmR (stepN a b n).1 (stepN a b n).2 = agmR a b ∧
      |(stepN a b n).1 - (stepN a b n).2| ≤ |a - b| / 2 ^ n := by
  induction n with
  | zero => simp [stepN, ha, hb]
  | succ n ih =>
    obtain ⟨p, q, h1, h2, h3⟩ := ih
    simp only [stepN]
    generalize (stepN a b n).1 = x at *
    generalize (stepN a b n).2 = y at *
    have hg := Real.sqrt_pos.2 (mul_pos p q)
    refine ⟨by positivity, hg, by rw [gaussI_step p q, h1], by rw [agmR_step p.le q.le, h2], ?_⟩
    have hm : min x y ≤ √(x * y) := Real.le_sqrt_of_sq_le (by
      rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (lt_min p q).le p.le)
    have hM : √(x * y) ≤ (x + y) / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by
      have := sq_nonneg (x - y); linarith only [this]⟩
    rw [abs_of_nonneg (by linarith only [hM]), pow_succ, ← div_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right h3 (by norm_num))
    rcases le_total x y with h | h
    · rw [min_eq_left h] at hm; rw [abs_of_nonpos (by linarith only [h])]; linarith only [hm]
    · rw [min_eq_right h] at hm; rw [abs_of_nonneg (by linarith only [h])]; linarith only [hm]

/-- **Gauss's theorem.** -/
theorem gaussI_eq (ha : 0 < a) (hb : 0 < b) : gaussI a b = π / (2 * agmR a b) := by
  have hF := agmR_pos ha hb
  -- both are between `π/2` over the larger and over the smaller of the pair
  have key : ∀ n : ℕ, ∃ m M : ℝ, 0 < m ∧ M - m ≤ |a - b| / 2 ^ n ∧ m ≤ agmR a b ∧ agmR a b ≤ M ∧
      π / 2 * M⁻¹ ≤ gaussI a b ∧ gaussI a b ≤ π / 2 * m⁻¹ := by
    intro n
    obtain ⟨p, q, h1, h2, h3⟩ := stepN_spec ha hb n
    generalize (stepN a b n).1 = x at *
    generalize (stepN a b n).2 = y at *
    refine ⟨min x y, max x y, lt_min p q, by rw [max_sub_min_eq_abs, abs_sub_comm]; exact h3,
      by rw [← h2]; exact min_le_agmR p.le q.le, by rw [← h2]; exact agmR_le_max p.le q.le, ?_⟩
    rw [← h1]
    exact gaussI_bounds (lt_min p q) (min_le_left _ _) (min_le_right _ _) (le_max_left _ _)
      (le_max_right _ _)
  have hp := Real.pi_pos
  have lim : Filter.Tendsto (fun n : ℕ => |a - b| / 2 ^ n) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul |a - b|
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow]; rfl
  -- `I·F` is within the gap of `π/2`, up to the bounded `I`
  have hI : 0 < gaussI a b := by
    obtain ⟨m, M, hm, -, h1, h2, h3, -⟩ := key 0
    exact lt_of_lt_of_le (mul_pos (by positivity) (inv_pos.2 (hF.trans_le h2))) h3
  have b1 : ∀ n : ℕ, |gaussI a b * agmR a b - π / 2| ≤ gaussI a b * (|a - b| / 2 ^ n) := by
    intro n
    obtain ⟨m, M, hm, h0, h1, h2, h3, h4⟩ := key n
    have hM := hF.trans_le h2
    have k3 : π / 2 ≤ gaussI a b * M := by
      have := mul_le_mul_of_nonneg_right h3 hM.le
      rwa [mul_assoc, inv_mul_cancel₀ hM.ne', mul_one] at this
    have k4 : gaussI a b * m ≤ π / 2 := by
      have := mul_le_mul_of_nonneg_right h4 hm.le
      rwa [mul_assoc, inv_mul_cancel₀ hm.ne', mul_one] at this
    have k5 := mul_le_mul_of_nonneg_left h0 hI.le
    have k6 := mul_le_mul_of_nonneg_left h1 hI.le
    have k7 := mul_le_mul_of_nonneg_left h2 hI.le
    rw [abs_le]; constructor <;> linarith only [k3, k4, k5, k6, k7]
  have l2 := lim.const_mul (gaussI a b)
  rw [mul_zero] at l2
  have := abs_nonpos_iff.1 (ge_of_tendsto' l2 b1)
  rw [eq_div_iff (by positivity)]
  linarith only [this]

/-- The complete elliptic integral of the first kind of the modulus `k`. -/
noncomputable def ellK (k : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, (√(1 - k ^ 2 * sin θ ^ 2))⁻¹

/-- `K(k) = π/(2·agm(1, √(1 - k²)))`. -/
theorem ellK_eq {k : ℝ} (hk : |k| < 1) : ellK k = π / (2 * agmR 1 (√(1 - k ^ 2))) := by
  have h : 0 < 1 - k ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one k).2 hk; linarith only [this]
  rw [← gaussI_eq one_pos (Real.sqrt_pos.2 h)]
  unfold ellK gaussI
  congr 1; funext θ
  congr 2
  unfold gD
  rw [Real.sq_sqrt h.le]
  have := sin_sq_add_cos_sq θ
  linear_combination -this

end Mathri.Real
