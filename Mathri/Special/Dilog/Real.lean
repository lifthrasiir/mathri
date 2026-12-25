/-
The real dilogarithm `Re Li₂(x) = -∫₀ˣ log|1-t|/t dt` (`dilog`) and what a program needs of it: its
derivative and continuity, the partial sums of `Σ xᵏ/k²` with their error (`dilog_series`), and the
functional equations that carry every real `x` to an argument in `[-1/2, 1/2]`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Dilog

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- `Re Li₂(x) = -∫₀ˣ log|1-t|/t dt` (Mathlib's `log` is that of the absolute value). -/
noncomputable def dilog (x : ℝ) : ℝ := -∫ t in (0 : ℝ)..x, Real.log (1 - t) / t

/-! ## The integral -/

private theorem hasDerivAt_log1 {t : ℝ} (h : t ≠ 1) :
    HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t := by
  have h1 : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  exact ((hasDerivAt_id t).const_sub 1).log h1

private theorem intble_log1 (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.log (1 - t)) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := 1 - a) (b := 1 - b)).comp_sub_left 1
  simpa using h

private theorem intble_near {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    IntervalIntegrable (fun t : ℝ => Real.log (1 - t) / t) volume a b := by
  have hc : ContinuousOn (dslope (fun t : ℝ => Real.log (1 - t)) 0) (Ioo (-1) 1) := by
    rw [continuousOn_dslope (Ioo_mem_nhds (by norm_num) (by norm_num))]
    refine ⟨fun t ht => (hasDerivAt_log1 ht.2.ne).continuousAt.continuousWithinAt,
      (hasDerivAt_log1 (by norm_num)).differentiableAt⟩
  have hs : uIcc a b ⊆ Ioo (-1) 1 := by
    intro t ht
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    rcases mem_uIcc.1 ht with h | h <;> constructor <;> linarith [h.1, h.2, h1.1, h1.2, h2.1, h2.2]
  refine ((hc.mono hs).intervalIntegrable).congr_ae ?_
  refine ae_restrict_of_ae ?_
  have : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [this] with t ht
  rw [dslope_of_ne _ ht, slope_def_field]; simp

private theorem intble_far {a b : ℝ} (h : (0 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun t : ℝ => Real.log (1 - t) / t) volume a b := by
  simp only [div_eq_mul_inv]
  refine (intble_log1 a b).mul_continuousOn ?_
  exact continuousOn_inv₀.mono fun t ht h0 => h (by rw [mem_singleton_iff.1 h0] at ht; exact ht)

private theorem intble0 (b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.log (1 - t) / t) volume 0 b := by
  rcases lt_trichotomy b 0 with h | h | h
  · refine (intble_near (a := 0) (b := -(1 / 2)) (by norm_num) (by norm_num [abs_of_pos])).trans
      (intble_far fun h0 => ?_)
    rcases mem_uIcc.1 h0 with g | g <;> linarith [g.1, g.2]
  · subst h; exact IntervalIntegrable.refl
  · refine (intble_near (a := 0) (b := 1 / 2) (by norm_num) (by norm_num [abs_of_pos])).trans
      (intble_far fun h0 => ?_)
    rcases mem_uIcc.1 h0 with g | g <;> linarith [g.1, g.2]

theorem intble (a b : ℝ) : IntervalIntegrable (fun t : ℝ => Real.log (1 - t) / t) volume a b :=
  (intble0 a).symm.trans (intble0 b)

theorem dilog_zero : dilog 0 = 0 := by simp [dilog]

theorem dilog_continuous : Continuous dilog :=
  (intervalIntegral.continuous_primitive intble 0).neg

theorem dilog_hasDerivAt {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    HasDerivAt dilog (-(Real.log (1 - x) / x)) x := by
  have hc : ContinuousAt (fun t : ℝ => Real.log (1 - t) / t) x :=
    (hasDerivAt_log1 h1).continuousAt.div continuousAt_id h0
  have hm : Measurable (fun t : ℝ => Real.log (1 - t) / t) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).div measurable_id
  exact (intervalIntegral.integral_hasDerivAt_right (intble 0 x)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc).neg

/-! ## Functions with a zero derivative -/

/-- A function with derivative zero on `(a, b)` and a limit `c` along a filter in it is `c`. -/
private theorem const_of_lim {F : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hd : ∀ x ∈ s, HasDerivAt F 0 x) {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ y in l, y ∈ s) {c : ℝ}
    (ht : Tendsto F l (𝓝 c)) {x : ℝ} (hx : x ∈ s) : F x = c := by
  have h : ∀ y ∈ s, F y = F x := fun y hy =>
    hs.is_const_of_deriv_eq_zero hc (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [hl] with y hy using (h y hy).symm

/-- `log(1+u)·log u → 0` and `log(1-u)·log u → 0` as `u → 0+`. -/
private theorem tendsto_loglog {g : ℝ → ℝ} (hg : ∀ u : ℝ, 0 < u → u < 1 / 2 → |g u| ≤ 2 * u) :
    Tendsto (fun u => g u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => 2 * |u * Real.log u|) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_mul_log.abs.const_mul 2).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine squeeze_zero_norm' ?_ h
  have hI : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hI] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu.1]
  have := mul_le_mul_of_nonneg_right (hg u hu.1 hu.2) (abs_nonneg (Real.log u))
  linarith

private theorem log1m_le {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) : |Real.log (1 - u)| ≤ 2 * u := by
  rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith))]
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - u by linarith)
  have : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

private theorem log1p_le {u : ℝ} (h0 : 0 < u) (_ : u < 1 / 2) : |Real.log (1 + u)| ≤ 2 * u := by
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
  linarith

/-! ## The series -/

/-- The partial sum `Σ_{k<n} x^(k+1)/(k+1)²`. -/
noncomputable def psum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2

private theorem psum_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (psum n) (∑ k ∈ Finset.range n, x ^ k / ((k : ℝ) + 1)) x := by
  unfold psum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (hasDerivAt_pow (k + 1) x).div_const (((k : ℝ) + 1) ^ 2)
  convert h using 1
  have : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast [Nat.add_sub_cancel]
  field_simp

private theorem deriv_err {t r : ℝ} (n : ℕ) (h0 : t ≠ 0) (ht : |t| ≤ r) (hr : r < 1) :
    |-(Real.log (1 - t) / t) - ∑ k ∈ Finset.range n, t ^ k / ((k : ℝ) + 1)| ≤ r ^ n / (1 - r) := by
  have h := Real.abs_log_sub_add_sum_range_le (lt_of_le_of_lt ht hr) n
  have hp : 0 < |t| := abs_pos.2 h0
  have e : -(Real.log (1 - t) / t) - ∑ k ∈ Finset.range n, t ^ k / ((k : ℝ) + 1) =
      -((∑ i ∈ Finset.range n, t ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - t)) / t := by
    have : ∑ i ∈ Finset.range n, t ^ (i + 1) / ((i : ℝ) + 1) =
        t * ∑ k ∈ Finset.range n, t ^ k / ((k : ℝ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [this]; field_simp; ring
  rw [e, abs_div, abs_neg, div_le_iff₀ hp]
  refine h.trans ?_
  rw [pow_succ, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  exact div_le_div₀ (pow_nonneg (hp.le.trans ht) n) (pow_le_pow_left₀ hp.le ht n) (by linarith)
    (by linarith)

/-- The mean value theorem between `0` and `x`, for a function differentiable off `0`. -/
private theorem mv0 {F F' : ℝ → ℝ} {C x : ℝ} (hc : Continuous F)
    (hd : ∀ t, t ≠ 0 → |t| ≤ |x| → HasDerivAt F (F' t) t)
    (hb : ∀ t, t ≠ 0 → |t| ≤ |x| → |F' t| ≤ C) : |F x - F 0| ≤ C * |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope F F' h hc.continuousOn fun t ht =>
      hd t ht.2.ne (by rw [abs_of_neg ht.2, abs_of_neg h]; linarith [ht.1])
    have hb' := hb c hc1.2.ne (by rw [abs_of_neg hc1.2, abs_of_neg h]; linarith [hc1.1])
    have hx : 0 - x ≠ 0 := by linarith
    rw [eq_div_iff hx] at hc2
    rw [abs_sub_comm, ← hc2, abs_mul, zero_sub, abs_neg]
    exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  · subst h; simp
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope F F' h hc.continuousOn fun t ht =>
      hd t ht.1.ne' (by rw [abs_of_pos ht.1, abs_of_pos h]; exact ht.2.le)
    have hb' := hb c hc1.1.ne' (by rw [abs_of_pos hc1.1, abs_of_pos h]; exact hc1.2.le)
    have hx : x - 0 ≠ 0 := by linarith
    rw [eq_div_iff hx] at hc2
    rw [← hc2, abs_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)

/-- **The series**: the partial sum of `n` terms is within `rⁿ/(1-r)·|x|`, `|x| ≤ r < 1`. -/
theorem dilog_series (n : ℕ) {x r : ℝ} (hx : |x| ≤ r) (hr : r < 1) :
    |dilog x - psum n x| ≤ r ^ n / (1 - r) * |x| := by
  have hcp : Continuous (psum n) :=
    continuous_iff_continuousAt.2 fun t => (psum_hasDerivAt n t).continuousAt
  have h := mv0 (x := x) (dilog_continuous.sub hcp)
    (fun t h0 ht => (dilog_hasDerivAt h0 (by
      rintro rfl; rw [abs_one] at ht; linarith)).sub (psum_hasDerivAt n t))
    (fun t h0 ht => deriv_err n h0 (ht.trans hx) hr)
  have e : psum n 0 = 0 := by simp [psum]
  simpa [dilog_zero, e] using h

/-- `Li₂` is Lipschitz near `0`. -/
theorem dilog_lip {x y : ℝ} (hx : |x| ≤ 51 / 100) (hy : |y| ≤ 51 / 100) :
    |dilog x - dilog y| ≤ 3 * |x - y| := by
  have key : ∀ a b : ℝ, -(51 / 100) ≤ a → b ≤ 51 / 100 → a < b → (0 ≤ a ∨ b ≤ 0) →
      |dilog b - dilog a| ≤ 3 * (b - a) := by
    intro a b ha hb hab h0
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope dilog (fun t => -(Real.log (1 - t) / t)) hab
      dilog_continuous.continuousOn fun t ht => dilog_hasDerivAt
        (by rcases h0 with h | h
            · exact (lt_of_le_of_lt h ht.1).ne'
            · exact (lt_of_lt_of_le ht.2 h).ne) (by linarith [ht.2] : t < 1).ne
    have hc0 : c ≠ 0 := by
      rcases h0 with h | h
      · exact (lt_of_le_of_lt h hc1.1).ne'
      · exact (lt_of_lt_of_le hc1.2 h).ne
    have h := deriv_err 0 hc0 (r := 51 / 100) (abs_le.2 ⟨by linarith [hc1.1], by linarith [hc1.2]⟩)
      (by norm_num)
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero] at h
    have hp : 0 < b - a := by linarith
    rw [eq_div_iff hp.ne'] at hc2
    rw [← hc2, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (h.trans (by norm_num)) hp.le
  have key2 : ∀ a b : ℝ, -(51 / 100) ≤ a → b ≤ 51 / 100 → a < b →
      |dilog b - dilog a| ≤ 3 * (b - a) := by
    intro a b ha hb hab
    rcases le_or_gt 0 a with h | h
    · exact key a b ha hb hab (Or.inl h)
    rcases le_or_gt b 0 with h' | h'
    · exact key a b ha hb hab (Or.inr h')
    have h1 := key a 0 ha (by norm_num) h (Or.inr le_rfl)
    have h2 := key 0 b (by norm_num) hb h' (Or.inl le_rfl)
    have := abs_add_le (dilog b - dilog 0) (dilog 0 - dilog a)
    rw [sub_add_sub_cancel] at this
    linarith
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  rcases lt_trichotomy x y with h | h | h
  · have := key2 x y hx'.1 hy'.2 h
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (by linarith : 0 < y - x)]; exact this
  · subst h; simp
  · have := key2 y x hy'.1 hx'.2 h
    rw [abs_of_pos (by linarith : 0 < x - y)]; exact this

/-- `Li₂(1) = π²/6`. -/
theorem dilog_one : dilog 1 = π ^ 2 / 6 := by
  have hz : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
    simpa using h
  set G : ℝ → ℝ := fun x => ∑' k : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 with hG
  have hb : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      ‖x ^ (k + 1) / ((k : ℝ) + 1) ^ 2‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hx.1 _) (by positivity))]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (by positivity)
  have hGc : ContinuousOn G (Icc 0 1) :=
    continuousOn_tsum (fun k => by fun_prop) hz.summable hb
  have hGe : ∀ x ∈ Ico (0 : ℝ) 1, dilog x = G x := by
    intro x hx
    have hs : Summable fun k : ℕ => x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 :=
      Summable.of_norm_bounded hz.summable fun k => hb k x ⟨hx.1, hx.2.le⟩
    refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
    have hp : Tendsto (fun n : ℕ => x ^ n / (1 - x) * |x|) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2).div_const (1 - x)).mul_const |x|
      simpa using this
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hp)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact dilog_series n (abs_of_nonneg hx.1).le hx.2
  have h1 : Tendsto dilog (𝓝[<] 1) (𝓝 (dilog 1)) :=
    dilog_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) :=
    (hGc 1 (by simp)).tendsto.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  have h3 : dilog 1 = G 1 := by
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with y hy using hGe y ⟨hy.1.le, hy.2⟩
  rw [h3, hG, ← hz.tsum_eq]
  simp

/-! ## The functional equations -/

/-- **Reflection**: `Li₂(x) + Li₂(1-x) = π²/6 - log x log(1-x)`, `0 < x < 1`. -/
theorem dilog_reflect {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    dilog x = π ^ 2 / 6 - Real.log x * Real.log (1 - x) - dilog (1 - x) := by
  have h := const_of_lim (F := fun y => dilog y + dilog (1 - y) + Real.log (1 - y) * Real.log y)
    (s := Ioo 0 1) isOpen_Ioo isPreconnected_Ioo (l := 𝓝[>] 0) (c := π ^ 2 / 6) ?_ ?_ ?_ ⟨h0, h1⟩
  · have h' : dilog x + dilog (1 - x) + Real.log (1 - x) * Real.log x = π ^ 2 / 6 := h
    linarith
  · intro y hy
    have a0 : y ≠ 0 := hy.1.ne'
    have a1 : (1 : ℝ) - y ≠ 0 := by linarith [hy.2]
    have d1 := dilog_hasDerivAt a0 hy.2.ne
    have d2 := (dilog_hasDerivAt a1 (by linarith [hy.1] : (1 : ℝ) - y < 1).ne).comp y
      ((hasDerivAt_id y).const_sub 1)
    have d3 := (hasDerivAt_log1 hy.2.ne).mul (Real.hasDerivAt_log a0)
    refine ((d1.add d2).add d3).congr_deriv ?_
    rw [sub_sub_cancel]; field_simp; ring
  · exact Ioo_mem_nhdsGT zero_lt_one
  · have t1 : Tendsto (fun y => dilog y + dilog (1 - y)) (𝓝[>] 0) (𝓝 (dilog 0 + dilog (1 - 0))) :=
      ((dilog_continuous.add (dilog_continuous.comp (continuous_const.sub continuous_id))).tendsto
        0).mono_left nhdsWithin_le_nhds
    have t2 := t1.add (tendsto_loglog (g := fun u => Real.log (1 - u)) fun u => log1m_le)
    simpa [dilog_zero, dilog_one] using t2

/-- `x > 1`, to `1 - 1/x`. -/
theorem dilog_gt_one {x : ℝ} (h1 : 1 < x) :
    dilog x = π ^ 2 / 6 + Real.log x * (1 / 2 * Real.log x - Real.log (x - 1)) +
      dilog ((x - 1) / x) := by
  have h := const_of_lim (F := fun u => dilog (1 + u) - 1 / 2 * Real.log (1 + u) ^ 2 +
      Real.log (1 + u) * Real.log u - dilog (u / (1 + u)))
    (s := Ioi 0) isOpen_Ioi isPreconnected_Ioi (l := 𝓝[>] 0) (c := π ^ 2 / 6) ?_ ?_ ?_
    (show x - 1 ∈ Ioi (0 : ℝ) from by simpa using h1)
  · have h' : dilog (1 + (x - 1)) - 1 / 2 * Real.log (1 + (x - 1)) ^ 2 +
        Real.log (1 + (x - 1)) * Real.log (x - 1) - dilog ((x - 1) / (1 + (x - 1))) = π ^ 2 / 6 := h
    rw [add_sub_cancel] at h'; linarith
  · intro y hy
    have hy : 0 < y := hy
    have a0 : y ≠ 0 := hy.ne'
    have a1 : 1 + y ≠ 0 := by linarith
    have d0 : HasDerivAt (fun u : ℝ => 1 + u) 1 y := (hasDerivAt_id y).const_add 1
    have d1 := (dilog_hasDerivAt a1 (by linarith : (1 : ℝ) < 1 + y).ne').comp y d0
    have d2 := d0.log a1
    have d3 := d2.mul (Real.hasDerivAt_log a0)
    have d4 := (d2.pow 2).const_mul (1 / 2 : ℝ)
    have d5 := (hasDerivAt_id y).div d0 a1
    have a2 : y / (1 + y) ≠ 0 := div_ne_zero a0 a1
    have a3 : y / (1 + y) ≠ 1 := by
      intro e; rw [div_eq_one_iff_eq a1] at e; linarith
    have d6 := (dilog_hasDerivAt a2 a3).comp y d5
    refine (((d1.sub d4).add d3).sub d6).congr_deriv ?_
    have e1 : Real.log (1 - (1 + y)) = Real.log y := by
      rw [show 1 - (1 + y) = -y by ring, Real.log_neg_eq_log]
    have e2 : Real.log (1 - y / (1 + y)) = -Real.log (1 + y) := by
      rw [show 1 - y / (1 + y) = (1 + y)⁻¹ by field_simp; ring, Real.log_inv]
    simp only [id, e1, e2]
    field_simp; ring
  · exact self_mem_nhdsWithin
  · have c1 : ContinuousAt (fun u : ℝ => dilog (1 + u) - 1 / 2 * Real.log (1 + u) ^ 2 -
        dilog (u / (1 + u))) 0 := by
      refine ((dilog_continuous.comp (continuous_const.add continuous_id)).continuousAt.sub
        (((((continuous_const.add continuous_id).continuousAt).log (by norm_num)).pow 2).const_mul
          _)).sub (dilog_continuous.continuousAt.comp
            (continuousAt_id.div (continuous_const.add continuous_id).continuousAt (by norm_num)))
    have t2 := (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).add
      (tendsto_loglog (g := fun u => Real.log (1 + u)) fun u => log1p_le)
    simp only [add_zero, Real.log_one, dilog_one, zero_div, dilog_zero] at t2
    refine (t2.congr fun u => by ring).trans ?_
    norm_num

/-- **Inversion** for `x > 1`: `Li₂(x) = π²/3 - ½log²x - Li₂(1/x)`. -/
theorem dilog_inv {x : ℝ} (h1 : 1 < x) :
    dilog x = π ^ 2 / 3 - 1 / 2 * Real.log x ^ 2 - dilog (1 / x) := by
  have hx : 0 < x := by linarith
  have h := dilog_gt_one h1
  have r := dilog_reflect (x := 1 / x) (by positivity) (by rw [div_lt_one hx]; exact h1)
  have e : 1 - 1 / x = (x - 1) / x := by field_simp
  rw [e, one_div, Real.log_inv, Real.log_div (by linarith) hx.ne', ← one_div] at r
  rw [h, r]; ring

/-- **Landen**: `Li₂(x) = -½log²(1-x) - Li₂(x/(x-1))`, `x < 0`. -/
theorem dilog_landen {x : ℝ} (h0 : x < 0) :
    dilog x = -(1 / 2 * Real.log (1 - x) ^ 2) - dilog (x / (x - 1)) := by
  have h := const_of_lim (F := fun u => dilog u + 1 / 2 * Real.log (1 - u) ^ 2 + dilog (u / (u - 1)))
    (s := Iio 0) isOpen_Iio isPreconnected_Iio (l := 𝓝[<] 0) (c := 0) ?_ ?_ ?_ h0
  · have h' : dilog x + 1 / 2 * Real.log (1 - x) ^ 2 + dilog (x / (x - 1)) = 0 := h
    linarith
  · intro y hy
    have hy : y < 0 := hy
    have a1 : y - 1 ≠ 0 := by linarith
    have a1' : 1 - y ≠ 0 := by linarith
    have d1 := dilog_hasDerivAt hy.ne (by linarith : y < 1).ne
    have d4 := ((hasDerivAt_log1 (by linarith : y < 1).ne).pow 2).const_mul (1 / 2 : ℝ)
    have d5 := (hasDerivAt_id y).div ((hasDerivAt_id y).sub_const 1) a1
    have a2 : y / (y - 1) ≠ 0 := div_ne_zero hy.ne a1
    have a3 : y / (y - 1) ≠ 1 := by
      intro e; rw [div_eq_one_iff_eq a1] at e; linarith
    have d6 := (dilog_hasDerivAt a2 a3).comp y d5
    refine ((d1.add d4).add d6).congr_deriv ?_
    have e2 : Real.log (1 - y / (y - 1)) = -Real.log (1 - y) := by
      have : 1 - y / (y - 1) = (1 - y)⁻¹ := by
        rw [show y - 1 = -(1 - y) by ring]; field_simp; ring
      rw [this, Real.log_inv]
    simp only [id, e2]
    have := hy.ne
    rw [show y - 1 = -(1 - y) by ring]
    field_simp; ring
  · exact self_mem_nhdsWithin
  · have c1 : ContinuousAt (fun u : ℝ => dilog u + 1 / 2 * Real.log (1 - u) ^ 2 +
        dilog (u / (u - 1))) 0 := by
      refine (dilog_continuous.continuousAt.add
        (((((continuous_const.sub continuous_id).continuousAt).log (by norm_num)).pow 2).const_mul
          _)).add (dilog_continuous.continuousAt.comp
            (continuousAt_id.div (continuous_id.sub continuous_const).continuousAt (by norm_num)))
    have t := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
    simpa [dilog_zero] using t

private theorem dilog_neg_one : dilog (-1) = -(π ^ 2 / 12) := by
  have h1 := dilog_landen (x := -1) (by norm_num)
  have h2 := dilog_reflect (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h1 h2
  have e : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [e] at h2
  rw [h1]; linarith

/-- **Inversion** for `x < 0`: `Li₂(x) = -π²/6 - ½log²(-x) - Li₂(1/x)`. -/
theorem dilog_inv_neg {x : ℝ} (h0 : x < 0) :
    dilog x = -(π ^ 2 / 6) - 1 / 2 * Real.log (-x) ^ 2 - dilog (1 / x) := by
  have hd : ∀ y ∈ Iio (0 : ℝ),
      HasDerivAt (fun u => dilog u + 1 / 2 * Real.log (-u) ^ 2 + dilog (1 / u)) 0 y := by
    intro y hy
    have hy : y < 0 := hy
    have d1 := dilog_hasDerivAt hy.ne (by linarith : y < 1).ne
    have d4 := (((hasDerivAt_neg y).log (by linarith : -y ≠ 0)).pow 2).const_mul (1 / 2 : ℝ)
    have a2 : 1 / y ≠ 0 := one_div_ne_zero hy.ne
    have a3 : 1 / y < 1 := lt_trans (one_div_neg.2 hy) one_pos
    have d5 := (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id y) hy.ne
    have d6 := (dilog_hasDerivAt a2 a3.ne).comp y d5
    refine ((d1.add d4).add d6).congr_deriv ?_
    have e2 : Real.log (1 - 1 / y) = Real.log (1 - y) - Real.log (-y) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      congr 1; have := hy.ne; field_simp; ring
    simp only [id, e2]
    have := hy.ne
    field_simp; ring
  have hc : (fun u => dilog u + 1 / 2 * Real.log (-u) ^ 2 + dilog (1 / u)) x =
      (fun u => dilog u + 1 / 2 * Real.log (-u) ^ 2 + dilog (1 / u)) (-1) :=
    isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) h0 (by norm_num)
  have hc' : dilog x + 1 / 2 * Real.log (-x) ^ 2 + dilog (1 / x) =
      dilog (-1) + 1 / 2 * Real.log (- -1) ^ 2 + dilog (1 / -1) := hc
  rw [show (1 : ℝ) / -1 = -1 by norm_num, neg_neg, Real.log_one, dilog_neg_one] at hc'
  linarith

/-- `x < 0`, to `1/(1-x)`: inversion, then Landen. -/
theorem dilog_neg_mid {x : ℝ} (h0 : x < 0) :
    dilog x = -(π ^ 2 / 6) + Real.log (1 - x) * (1 / 2 * Real.log (1 - x) - Real.log (-x)) +
      dilog (1 / (1 - x)) := by
  have h1 := dilog_inv_neg h0
  have h2 := dilog_landen (x := 1 / x) (one_div_neg.2 h0)
  have e1 : 1 / x / (1 / x - 1) = 1 / (1 - x) := by
    have : 1 - x ≠ 0 := by linarith
    have := h0.ne
    have : 1 / x - 1 ≠ 0 := by
      have := one_div_neg.2 h0; linarith
    field_simp
  have e2 : Real.log (1 - 1 / x) = Real.log (1 - x) - Real.log (-x) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1; have := h0.ne; field_simp; ring
  rw [e1, e2] at h2
  rw [h1, h2]; ring

/-- `Li₂` decreases from `2` on. -/
theorem dilog_anti {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) : dilog y ≤ dilog x := by
  have h : AntitoneOn dilog (Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) dilog_continuous.continuousOn ?_ ?_
    · intro t ht; rw [interior_Ici] at ht
      have ht : 2 < t := ht
      exact (dilog_hasDerivAt (by linarith) (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht : 2 < t := ht
      rw [(dilog_hasDerivAt (by linarith) (by linarith)).deriv,
        show 1 - t = -(t - 1) by ring, Real.log_neg_eq_log]
      have := div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ t - 1)) (by linarith : (0 : ℝ) ≤ t)
      linarith
  exact h hx (hx.trans hy) hy

end Mathri.Special.Dilog
