/-
`erfi` against polynomials, from its differential equation, for the binary32 kernel:

* `g x = e^(-x²)·erfi x` satisfies `g' = 2/√π - 2x·g`, `g 0 = 0`. A polynomial `F` around `c` whose
  residual `F'(h) + 2(c + h)·F(h) - 2/√π` is at most `ε` on `|h| ≤ r`, `r ≤ c`, and which is within
  `E` of `g` at the left end, is within `E + 2rε` of it on the whole cell (`g_step`): the equation
  damps an earlier error. So a chain of cells from `0` encloses `g` (`Mathri.Special.Erfi.F32.Cert`).
* Near `0`, `a·Q(a²)` against `erfi a`: within `ε·|a|` when the derivative `Q(z) + 2z·Q'(z)` is
  within `ε` of `2/√π·e^z`, `z = a²` (`small_step`), a relative bound.
-/
module

public import Mathri.Special.Erfi.Spec
public import Mathri.Real.ListPoly
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Erfi

open Mathri.Real

/-- `2/√π`. -/
noncomputable def kpi : ℝ := 2 / √Real.pi

theorem kpi_one : 1 ≤ kpi := by
  unfold kpi
  rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos), one_mul, Real.sqrt_le_left (by norm_num)]
  linarith only [Real.pi_lt_four]

theorem hasDerivAt_erfi (x : ℝ) : HasDerivAt erfi (kpi * Real.exp (x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

theorem erfi_zero : erfi 0 = 0 := by unfold erfi; simp

theorem erfi_neg (x : ℝ) : erfi (-x) = -erfi x := by
  have h : ∀ y, HasDerivAt (fun y => erfi (-y) + erfi y) 0 y := fun y => by
    have h1 := (hasDerivAt_erfi (-y)).comp y (hasDerivAt_neg y)
    have h2 := h1.add (hasDerivAt_erfi y)
    refine h2.congr_deriv ?_
    rw [neg_sq]; ring
  have := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0
  simp only [neg_zero, erfi_zero, add_zero] at this
  linarith only [this]

theorem erfi_mono : StrictMono erfi :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_erfi x).deriv]
    have := kpi_one
    have := Real.exp_pos (x ^ 2)
    positivity

theorem erfi_pos {x : ℝ} (h : 0 < x) : 0 < erfi x := erfi_zero ▸ erfi_mono h

/-- `x ≤ erfi x` for `x ≥ 0`. -/
theorem le_erfi {x : ℝ} (h : 0 ≤ x) : x ≤ erfi x := by
  have hm : Monotone fun y => erfi y - y := by
    have hd : ∀ y, HasDerivAt (fun y => erfi y - y) (kpi * Real.exp (y ^ 2) - 1) y :=
      fun y => (hasDerivAt_erfi y).sub (hasDerivAt_id y)
    refine monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => ?_
    rw [(hd y).deriv]
    have h1 := mul_le_mul kpi_one (Real.one_le_exp (sq_nonneg y)) (by norm_num)
      (by linarith only [kpi_one])
    linarith only [h1]
  have := hm h
  simp only [erfi_zero, sub_zero] at this
  linarith only [this]

/-- The derivative of a polynomial. -/
def pder : List ℚ → List ℚ
  | [] => []
  | _ :: cs => padd cs (0 :: pder cs)

theorem hasDerivAt_pv : ∀ (p : List ℚ) (x : ℝ), HasDerivAt (pv p) (pv (pder p) x) x
  | [], x => by simpa [pder, pv] using hasDerivAt_const x (0 : ℝ)
  | c :: cs, x => by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_pv cs x)).const_add (c : ℝ)
    refine h.congr_deriv ?_
    simp only [pder, pv_padd, pv_cons, id]; push_cast; ring

/-- `e^(-x²)·erfi x`. -/
noncomputable def g (x : ℝ) : ℝ := Real.exp (-x ^ 2) * erfi x

theorem erfi_eq (x : ℝ) : erfi x = Real.exp (x ^ 2) * g x := by
  unfold g; rw [← mul_assoc, ← Real.exp_add]; simp

theorem kpi_two : kpi ≤ 2 := by
  unfold kpi
  rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
  have : (1 : ℝ) ≤ √Real.pi := by
    rw [Real.le_sqrt' one_pos]; linarith only [Real.pi_gt_three]
  linarith only [this]

/-- `g x ≤ 2x` for `x ≥ 0`. -/
theorem g_le {x : ℝ} (hx : 0 ≤ x) : g x ≤ 2 * x := by
  have hB := Real.exp_pos (x ^ 2)
  have hmv := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2 * Real.exp (x ^ 2)) (fun t _ => (hasDerivAt_erfi t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by linarith only [kpi_one] : 0 < kpi)]
      exact mul_le_mul kpi_two (Real.exp_le_exp.2 (pow_le_pow_left₀ ht.1 ht.2 2))
        (Real.exp_pos _).le (by norm_num))
    (Set.left_mem_Icc.2 hx) (Set.right_mem_Icc.2 hx)
  rw [erfi_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at hmv
  have h1 := (le_abs_self _).trans hmv
  rw [erfi_eq] at h1
  refine le_of_mul_le_mul_left ?_ hB
  linarith only [h1]

/-- **One cell.** -/
theorem g_step {F : List ℚ} {c r E ε : ℝ} (hc : r ≤ c) (hε : 0 ≤ ε)
    (hres : ∀ h : ℝ, |h| ≤ r → |pv (pder F) h + 2 * (c + h) * pv F h - kpi| ≤ ε)
    (h0 : |pv F (-r) - g (c - r)| ≤ E) {h : ℝ} (hh : |h| ≤ r) :
    |pv F h - g (c + h)| ≤ E + 2 * r * ε := by
  obtain ⟨a1, a2⟩ := abs_le.1 hh
  set U : ℝ → ℝ := fun t => Real.exp ((c + t) ^ 2) * pv F t - erfi (c + t) with hU
  have hd : ∀ t, HasDerivAt U
      (Real.exp ((c + t) ^ 2) * (pv (pder F) t + 2 * (c + t) * pv F t - kpi)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => c + t) 1 t := (hasDerivAt_id t).const_add c
    have h2 := (h1.pow 2).exp.mul (hasDerivAt_pv F t)
    have h3 := (hasDerivAt_erfi (c + t)).comp t h1
    refine (h2.sub h3).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; ring
  set B := Real.exp ((c + h) ^ 2) with hB
  have hB0 : 0 < B := Real.exp_pos _
  have hexp : ∀ t ∈ Set.Icc (-r) h, Real.exp ((c + t) ^ 2) ≤ B := fun t ht => by
    refine Real.exp_le_exp.2 (pow_le_pow_left₀ (by linarith only [ht.1, hc]) ?_ 2)
    linarith only [ht.2]
  have hmv := (convex_Icc (-r) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := U) (C := B * ε) (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hexp t ht) (hres t (abs_le.2 ⟨ht.1, ht.2.trans a2⟩)) (abs_nonneg _) hB0.le)
    (Set.left_mem_Icc.2 a1) (Set.right_mem_Icc.2 a1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith only [a1] : 0 ≤ h - -r)] at hmv
  -- both ends of `U` as multiples of the error
  have e1 : ∀ t, U t = Real.exp ((c + t) ^ 2) * (pv F t - g (c + t)) := fun t => by
    simp only [hU]; rw [mul_sub, ← erfi_eq]
  have hl : |U (-r)| ≤ B * E := by
    rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hexp _ (Set.left_mem_Icc.2 a1)) h0 (abs_nonneg _) hB0.le
  have h4 := abs_add_le (U h - U (-r)) (U (-r))
  rw [sub_add_cancel] at h4
  have h5 : B * ε * (h - -r) ≤ B * (2 * r * ε) := by
    have := mul_le_mul_of_nonneg_left (by linarith only [a2] : h - -r ≤ 2 * r)
      (mul_nonneg hB0.le hε)
    linarith only [this]
  have h6 : |U h| = B * |pv F h - g (c + h)| := by
    rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [h6] at h4
  refine le_of_mul_le_mul_left ?_ hB0
  linarith only [h4, hl, hmv, h5]

/-- **Near `0`.** -/
theorem small_step {Q : List ℚ} {r ε : ℝ}
    (hres : ∀ t : ℝ, |t| ≤ r →
      |pv Q (t ^ 2) + 2 * t ^ 2 * pv (pder Q) (t ^ 2) - kpi * Real.exp (t ^ 2)| ≤ ε)
    {a : ℝ} (ha : |a| ≤ r) : |a * pv Q (a ^ 2) - erfi a| ≤ ε * |a| := by
  have hr : 0 ≤ r := (abs_nonneg a).trans ha
  have hd : ∀ t, HasDerivAt (fun t : ℝ => t * pv Q (t ^ 2) - erfi t)
      (pv Q (t ^ 2) + 2 * t ^ 2 * pv (pder Q) (t ^ 2) - kpi * Real.exp (t ^ 2)) t := fun t => by
    have h1 := (hasDerivAt_pv Q (t ^ 2)).comp t (hasDerivAt_pow 2 t)
    refine (((hasDerivAt_id t).mul h1).sub (hasDerivAt_erfi t)).congr_deriv ?_
    simp only [id, Function.comp]; push_cast; ring
  have hmv := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]; exact hres t (abs_le.2 ⟨ht.1, ht.2⟩))
    (x := 0) (y := a) ⟨by linarith only [hr], hr⟩ ⟨(abs_le.1 ha).1, (abs_le.1 ha).2⟩
  simpa [erfi_zero] using hmv

end Mathri.Special.Erfi
