/-
The principal square root on complex numbers and its parts, without cancellation: with
`t = √((|w| + |u|)/2)`, the square root of `w = u + iv` has the parts `t` and `v/(2t)`, the larger
one real for `u ≥ 0` and imaginary for `u < 0`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathri.Hypot.Spec

@[expose] public section

namespace Mathri.Complex

open Mathri.Hypot (norm)

/-- The principal square root: argument in `(-π/2, π/2]`, with the negative real axis (as reals)
mapped to the positive imaginary one. -/
noncomputable def csqrtC (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

/-- The larger part of `√(u + iv)`, in magnitude. -/
noncomputable def sqBig (u v : ℝ) : ℝ := √((norm u v + |u|) / 2)

/-- The smaller part of `√(u + iv)`, in magnitude (`0` at the origin). -/
noncomputable def sqOth (u v : ℝ) : ℝ := |v| / (sqBig u v + sqBig u v)

/-- The real part of `√(u + iv)`. -/
noncomputable def sqRe (u v : ℝ) : ℝ := if u < 0 then sqOth u v else sqBig u v

/-- The magnitude of the imaginary part of `√(u + iv)`. -/
noncomputable def sqIm (u v : ℝ) : ℝ := if u < 0 then sqBig u v else sqOth u v

theorem norm_nonneg' (u v : ℝ) : 0 ≤ norm u v := Real.sqrt_nonneg _

theorem norm_sq (u v : ℝ) : norm u v ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)

theorem abs_le_norm (u v : ℝ) : |u| ≤ norm u v :=
  Real.abs_le_sqrt (by linarith only [sq_nonneg v])

theorem abs_le_norm' (u v : ℝ) : |v| ≤ norm u v :=
  Real.abs_le_sqrt (by linarith only [sq_nonneg u])

theorem norm_abs (u v : ℝ) : norm u |v| = norm u v := by unfold Hypot.norm; rw [sq_abs]

theorem norm_eq (u v : ℝ) : ‖(⟨u, v⟩ : ℂ)‖ = norm u v := by
  rw [Complex.norm_def, Complex.normSq_mk]; unfold Hypot.norm; congr 1; ring

theorem sqBig_nonneg (u v : ℝ) : 0 ≤ sqBig u v := Real.sqrt_nonneg _

theorem sqOth_nonneg (u v : ℝ) : 0 ≤ sqOth u v :=
  div_nonneg (abs_nonneg _) (add_nonneg (sqBig_nonneg _ _) (sqBig_nonneg _ _))

theorem sqRe_nonneg (u v : ℝ) : 0 ≤ sqRe u v := by
  unfold sqRe; split_ifs; exacts [sqOth_nonneg _ _, sqBig_nonneg _ _]

theorem sqIm_nonneg (u v : ℝ) : 0 ≤ sqIm u v := by
  unfold sqIm; split_ifs; exacts [sqBig_nonneg _ _, sqOth_nonneg _ _]

theorem sqBig_sq (u v : ℝ) : sqBig u v ^ 2 = (norm u v + |u|) / 2 :=
  Real.sq_sqrt (by have := norm_nonneg' u v; positivity)

/-- The larger part vanishes only at the origin. -/
theorem sqBig_eq_zero {u v : ℝ} (h : sqBig u v = 0) : u = 0 ∧ v = 0 := by
  have h1 := sqBig_sq u v
  rw [h] at h1
  have h2 := abs_le_norm u v
  have h3 := abs_le_norm' u v
  have h4 := abs_nonneg u
  have h5 := norm_nonneg' u v
  have h6 : norm u v = 0 := by linarith only [h1, h4, h5]
  rw [h6] at h2 h3
  exact ⟨abs_nonpos_iff.1 h2, abs_nonpos_iff.1 h3⟩

theorem sqBig_abs (u v : ℝ) : sqBig u |v| = sqBig u v := by unfold sqBig; rw [norm_abs]
theorem sqOth_abs (u v : ℝ) : sqOth u |v| = sqOth u v := by
  unfold sqOth; rw [sqBig_abs, abs_abs]
theorem sqRe_abs (u v : ℝ) : sqRe u |v| = sqRe u v := by unfold sqRe; rw [sqOth_abs, sqBig_abs]
theorem sqIm_abs (u v : ℝ) : sqIm u |v| = sqIm u v := by unfold sqIm; rw [sqOth_abs, sqBig_abs]

/-- The smaller part as a square root. -/
theorem sqOth_eq (u v : ℝ) : √((norm u v - |u|) / 2) = sqOth u v := by
  rcases eq_or_lt_of_le (sqBig_nonneg u v) with h | h
  · obtain ⟨rfl, rfl⟩ := sqBig_eq_zero h.symm
    unfold sqOth Hypot.norm; simp
  · rw [Real.sqrt_eq_iff_mul_self_eq (by have := abs_le_norm u v; linarith only [this])
      (sqOth_nonneg u v)]
    have h1 := sqBig_sq u v
    have h2 := norm_sq u v
    have h3 := sq_abs u
    have h4 := sq_abs v
    unfold sqOth
    rw [div_mul_div_comm, div_eq_div_iff (by norm_num) (by have := h.ne'; positivity)]
    have e : (sqBig u v + sqBig u v) * (sqBig u v + sqBig u v) = 2 * (norm u v + |u|) := by
      linear_combination 4 * h1
    rw [e]
    linear_combination 2 * h2 - 2 * h4 - 2 * h3

/-- **The parts of the square root.** -/
theorem csqrtC_re (u v : ℝ) : (csqrtC ⟨u, v⟩).re = sqRe u v := by
  unfold csqrtC
  rw [Complex.cpow_inv_two_re, norm_eq]
  unfold sqRe
  split_ifs with h
  · rw [← sqOth_eq, abs_of_neg h, sub_neg_eq_add]
  · unfold sqBig; rw [abs_of_nonneg (not_lt.1 h)]

theorem csqrtC_abs_im (u v : ℝ) : |(csqrtC ⟨u, v⟩).im| = sqIm u v := by
  unfold csqrtC
  rw [Complex.abs_cpow_inv_two_im, norm_eq]
  unfold sqIm
  split_ifs with h
  · unfold sqBig; rw [abs_of_neg h, sub_eq_add_neg]
  · rw [← sqOth_eq, abs_of_nonneg (not_lt.1 h)]

theorem csqrtC_im_nonneg {u v : ℝ} (h : 0 ≤ v) : 0 ≤ (csqrtC ⟨u, v⟩).im := by
  unfold csqrtC
  rw [Complex.cpow_inv_two_im_eq_sqrt (by exact h)]; exact Real.sqrt_nonneg _

theorem csqrtC_im_nonpos {u v : ℝ} (h : v < 0) : (csqrtC ⟨u, v⟩).im ≤ 0 := by
  unfold csqrtC
  rw [Complex.cpow_inv_two_im_eq_neg_sqrt (by exact h)]
  exact neg_nonpos.2 (Real.sqrt_nonneg _)

/-- The parts as Mathlib gives them. -/
theorem sqRe_eq (u v : ℝ) : sqRe u v = √((norm u v + u) / 2) := by
  rw [← csqrtC_re]; unfold csqrtC; rw [Complex.cpow_inv_two_re, norm_eq]

theorem sqIm_eq (u v : ℝ) : sqIm u v = √((norm u v - u) / 2) := by
  rw [← csqrtC_abs_im]; unfold csqrtC; rw [Complex.abs_cpow_inv_two_im, norm_eq]

/-- `√(-w)` is `√w` turned by a right angle: the parts change places. -/
theorem sqRe_neg (u v : ℝ) : sqRe (-u) v = sqIm u v := by
  rw [sqRe_eq, sqIm_eq, show norm (-u) v = norm u v by unfold Hypot.norm; rw [neg_sq]]; rfl

theorem sqIm_neg (u v : ℝ) : sqIm (-u) v = sqRe u v := by
  rw [← sqRe_neg, neg_neg]

theorem csqrtC_sq (z : ℂ) : csqrtC z * csqrtC z = z := by
  unfold csqrtC
  rcases eq_or_ne z 0 with rfl | h
  · rw [Complex.zero_cpow (by norm_num)]; simp
  · rw [← Complex.cpow_add _ _ h]; norm_num

end Mathri.Complex
