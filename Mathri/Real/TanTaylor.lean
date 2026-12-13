/-
The Taylor series of `tan` at a point `c ≥ 0`, with the Lagrange form of its remainder.

The derivatives of `tan` are polynomials in `tan` with natural coefficients (`tanQ`):
`tan^(n) = Q_n(tan)`, `Q_0 = X`, `Q_(n+1) = Q_n'·(1 + X²)` (`iteratedDeriv_tan`). So

  `tan(c + u) = Σ_{n ≤ D} Q_n(tan c)/n!·u^n + Q_(D+1)(tan ξ)/(D+1)!·u^(D+1)`,  `c ≤ ξ ≤ c + u`,

and every term grows with `tan c` and with `tan ξ ≤ tan(c + u)` (`qEval_mono`), which
`tan_add_le` bounds by `(T + 2U)/(1 - 2TU)`.
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open _root_.Real

namespace Mathri.Real

/-! ## Polynomials with natural coefficients -/

/-- A polynomial with natural coefficients, lowest first, by Horner's rule. -/
noncomputable def qEval : List ℕ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => a + t * qEval l t

/-- The sum of two polynomials. -/
def qAdd : List ℕ → List ℕ → List ℕ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: qAdd l m

/-- The derivative: `(a + X·p)' = p + X·p'`. -/
def qDer : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | _ :: l => qAdd l (0 :: qDer l)

/-- Times `1 + X²`. -/
def qMul : List ℕ → List ℕ := fun l => qAdd l (0 :: 0 :: l)

/-- The polynomial `Q_n` of `tan^(n) = Q_n(tan)`. -/
def tanQ : ℕ → List ℕ
  | 0 => [0, 1]
  | n + 1 => qMul (qDer (tanQ n))

private theorem qEval_add : ∀ (l m : List ℕ) (t : ℝ), qEval (qAdd l m) t = qEval l t + qEval m t
  | [], m, t => by simp [qAdd, qEval]
  | a :: l, [], t => by simp [qAdd, qEval]
  | a :: l, b :: m, t => by
    simp only [qAdd, qEval, qEval_add l m t]; push_cast; ring

private theorem qEval_cons_zero (l : List ℕ) (t : ℝ) : qEval (0 :: l) t = t * qEval l t := by
  simp [qEval]

private theorem hasDerivAt_qEval : ∀ (l : List ℕ) (t : ℝ), HasDerivAt (qEval l) (qEval (qDer l) t) t
  | [], t => by
    have : qEval [] = fun _ => 0 := funext fun _ => rfl
    rw [this]; exact hasDerivAt_const t 0
  | [a], t => by
    have : qEval [a] = fun _ => (a : ℝ) := funext fun s => by simp [qEval]
    rw [this]; simpa [qDer, qEval] using hasDerivAt_const t (a : ℝ)
  | a :: b :: l, t => by
    have e : qEval (a :: b :: l) = fun s => (a : ℝ) + s * qEval (b :: l) s :=
      funext fun s => rfl
    rw [e]
    have h := ((hasDerivAt_id t).mul (hasDerivAt_qEval (b :: l) t)).const_add (a : ℝ)
    simp only [id, one_mul] at h
    have e2 : qEval (qDer (a :: b :: l)) t = qEval (b :: l) t + t * qEval (qDer (b :: l)) t := by
      simp only [qDer]; rw [qEval_add, qEval_cons_zero]
    rw [e2]; exact h

private theorem qEval_mul (l : List ℕ) (t : ℝ) : qEval (qMul l) t = (1 + t ^ 2) * qEval l t := by
  simp only [qMul]; rw [qEval_add, qEval_cons_zero, qEval_cons_zero]; ring

theorem qEval_nonneg : ∀ (l : List ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ qEval l t
  | [], _, _ => le_rfl
  | a :: l, t, ht => by
    simp only [qEval]; have := qEval_nonneg l ht; positivity

/-- A polynomial with natural coefficients grows on `[0, ∞)`. -/
theorem qEval_mono : ∀ (l : List ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → qEval l s ≤ qEval l t
  | [], _, _, _, _ => le_rfl
  | a :: l, s, t, hs, hst => by
    simp only [qEval]
    have h1 := qEval_mono l hs hst
    have h2 := qEval_nonneg l hs
    have : s * qEval l s ≤ t * qEval l t :=
      mul_le_mul hst h1 h2 (le_trans hs hst)
    linarith only [this]

/-! ## The derivatives of `tan` -/

private theorem iteratedDeriv_tan : ∀ (n : ℕ) {x : ℝ}, cos x ≠ 0 →
    iteratedDeriv n tan x = qEval (tanQ n) (tan x)
  | 0, x, _ => by simp [tanQ, qEval]
  | n + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n tan =ᶠ[nhds x] fun y => qEval (tanQ n) (tan y) := by
      have ho : IsOpen {y : ℝ | cos y ≠ 0} := isOpen_ne_fun continuous_cos continuous_const
      filter_upwards [ho.mem_nhds hx] with y hy
      exact iteratedDeriv_tan n hy
    rw [hev.deriv_eq]
    have h := (hasDerivAt_qEval (tanQ n) (tan x)).comp x (hasDerivAt_tan hx)
    rw [show (fun y => qEval (tanQ n) (tan y)) = qEval (tanQ n) ∘ tan from rfl, h.deriv, tanQ,
      qEval_mul]
    have : 1 / cos x ^ 2 = 1 + tan x ^ 2 := by
      rw [tan_eq_sin_div_cos, div_pow]; field_simp; rw [add_comm, sin_sq_add_cos_sq]
    rw [this]; ring

private theorem cos_pos_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith only [h0, pi_pos], h1⟩

/-- **The Taylor series of `tan`** at `c ≥ 0`, for `0 ≤ u`, `c + u < π/2`. -/
theorem tan_taylor {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hcu : c + u < π / 2) (D : ℕ) :
    ∃ ξ, c ≤ ξ ∧ ξ ≤ c + u ∧ tan (c + u) =
      ∑ n ∈ Finset.range (D + 1), qEval (tanQ n) (tan c) / n.factorial * u ^ n +
        qEval (tanQ (D + 1)) (tan ξ) / (D + 1).factorial * u ^ (D + 1) := by
  rcases eq_or_lt_of_le hu with h | h
  · subst h
    refine ⟨c, le_rfl, by simp, ?_⟩
    rw [Finset.sum_range_succ']
    simp [tanQ, qEval]
  have hne : c ≠ c + u := by linarith only [h]
  have hcos : ∀ y ∈ Set.uIcc c (c + u), cos y ≠ 0 := fun y hy => by
    rw [Set.uIcc_of_le (by linarith only [h])] at hy
    exact (cos_pos_of_mem (le_trans hc hy.1) (lt_of_le_of_lt hy.2 hcu)).ne'
  have hcd : ∀ y ∈ Set.uIcc c (c + u), ContDiffAt ℝ (D + 1) tan y := fun y hy =>
    contDiffAt_tan.2 (hcos y hy)
  have hf : ContDiffOn ℝ (D + 1) tan (Set.uIcc c (c + u)) := fun y hy => (hcd y hy).contDiffWithinAt
  obtain ⟨ξ, hξ, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf
  rw [Set.uIoo_of_le (by linarith only [h])] at hξ
  refine ⟨ξ, hξ.1.le, hξ.2.le, ?_⟩
  rw [taylor_within_apply] at hT
  have hcm : c ∈ Set.uIcc c (c + u) := Set.left_mem_uIcc
  have e : ∑ k ∈ Finset.range (D + 1), ((k.factorial : ℝ)⁻¹ * (c + u - c) ^ k) •
      iteratedDerivWithin k tan (Set.uIcc c (c + u)) c =
      ∑ n ∈ Finset.range (D + 1), qEval (tanQ n) (tan c) / n.factorial * u ^ n := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : WithTop ℕ∞) ≤ (D + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans (Nat.le_succ D)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      ((hcd c hcm).of_le (by exact_mod_cast hk')) hcm, iteratedDeriv_tan k (hcos c hcm)]
    simp only [add_sub_cancel_left, smul_eq_mul]
    ring
  rw [e, iteratedDeriv_tan (D + 1) (hcos ξ (by
    rw [Set.uIcc_of_le (by linarith only [h])]; exact ⟨hξ.1.le, hξ.2.le⟩)),
    add_sub_cancel_left] at hT
  rw [← sub_eq_iff_eq_add', hT]
  ring

/-! ## A bound on `tan(c + U)` -/

/-- `tan U ≤ 2U` for `0 ≤ U ≤ 1`. -/
private theorem tan_le_two_mul {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) : tan U ≤ 2 * U := by
  have hc : 1 / 2 ≤ cos U := by
    have := one_sub_sq_div_two_le_cos (x := U)
    nlinarith only [this, h0, h1]
  have hs : sin U ≤ U := sin_le h0
  rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith only [hc])]
  nlinarith only [hs, hc, h0]

/-- **`tan(c + U)`**, `0 ≤ c < π/2`, `0 ≤ U ≤ 1`, from `tan c ≤ T` with `2TU < 1`: `c + U < π/2`
and `tan(c + U) ≤ (T + 2U)/(1 - 2TU)`. -/
theorem tan_add_le {c U T : ℝ} (hc0 : 0 ≤ c) (hc : c < π / 2) (hU0 : 0 ≤ U) (hU1 : U ≤ 1)
    (hT : tan c ≤ T) (hTU : 2 * T * U < 1) :
    c + U < π / 2 ∧ tan (c + U) ≤ (T + 2 * U) / (1 - 2 * T * U) := by
  have hpi := pi_gt_three
  have cc := cos_pos_of_mem hc0 hc
  have cu := cos_pos_of_mem hU0 (by linarith only [hU1, hpi])
  have tc0 : 0 ≤ tan c := tan_nonneg_of_nonneg_of_le_pi_div_two hc0 hc.le
  have tu0 : 0 ≤ tan U := tan_nonneg_of_nonneg_of_le_pi_div_two hU0 (by linarith only [hU1, hpi])
  have tu := tan_le_two_mul hU0 hU1
  have hT0 : 0 ≤ T := le_trans tc0 hT
  have hprod : tan c * tan U ≤ 2 * T * U := by
    have := mul_le_mul hT tu tu0 hT0; linarith only [this]
  have ecos : cos (c + U) = cos c * cos U * (1 - tan c * tan U) := by
    rw [cos_add, tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp
  have esin : sin (c + U) = cos c * cos U * (tan c + tan U) := by
    rw [sin_add, tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp
  have hd : 0 < 1 - tan c * tan U := by linarith only [hprod, hTU]
  have hcos : 0 < cos (c + U) := by rw [ecos]; positivity
  refine ⟨?_, ?_⟩
  · by_contra hn; push Not at hn
    have := cos_nonpos_of_pi_div_two_le_of_le hn (by linarith only [hc, hU1, hpi])
    linarith only [this, hcos]
  · rw [tan_eq_sin_div_cos, esin, ecos, mul_div_mul_left _ _ (by positivity)]
    rw [div_le_div_iff₀ hd (by linarith only [hTU])]
    have h1 : tan c + tan U ≤ T + 2 * U := by linarith only [hT, tu]
    have h2 : 1 - 2 * T * U ≤ 1 - tan c * tan U := by linarith only [hprod]
    have h3 : 0 ≤ tan c + tan U := by linarith only [tc0, tu0]
    exact mul_le_mul h1 h2 (by linarith only [hTU]) (by linarith only [hT0, hU0])

end Mathri.Real
