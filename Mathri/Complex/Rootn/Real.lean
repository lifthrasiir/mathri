/-
The principal `n`-th root `z^(1/n)` of a complex number (`crootC`), for any integer `n ≠ 0`: its parts
in polar form (`root_polar`), and in closed form for `n = -1` and `n = -2`.

The magnitudes come from the argument `φ = arg(x + i|y|)/|n|` in `[0, π/|n|]`, and the sign of the
imaginary part is that of `y·n`. For `|n| ≥ 3` the argument stays within `π/3`, where a relative error
of `φ` is one of `sin φ` and `cos φ` (`cos_pert`, `sin_pert`).
-/
module

public import Mathri.Complex.Sqrt.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace Mathri.Complex

open Hypot (norm)

/-- `z^(1/n)`, the principal `n`-th root. -/
noncomputable def crootC (z : ℂ) (n : ℤ) : ℂ := z ^ ((n : ℂ)⁻¹)

theorem crootC_one (z : ℂ) : crootC z 1 = z := by unfold crootC; simp

theorem crootC_two (z : ℂ) : crootC z 2 = csqrtC z := by unfold crootC csqrtC; norm_num

/-- The modulus of the root. -/
noncomputable def rootR (x y : ℝ) (n : ℤ) : ℝ := Real.exp (Real.log (norm x y) / n)

/-- The argument of the root, for `|y|` and `|n|`. -/
noncomputable def rootA (x y : ℝ) (n : ℤ) : ℝ := Complex.arg ⟨x, |y|⟩ / |(n : ℝ)|

theorem arg_abs_nonneg (x y : ℝ) : 0 ≤ Complex.arg ⟨x, |y|⟩ :=
  Complex.arg_nonneg_iff.2 (abs_nonneg y)

theorem arg_abs_eq (x y : ℝ) : (0 ≤ y → Complex.arg ⟨x, y⟩ = Complex.arg ⟨x, |y|⟩) ∧
    (y < 0 → Complex.arg ⟨x, y⟩ = -Complex.arg ⟨x, |y|⟩) := by
  constructor
  · intro h; rw [abs_of_nonneg h]
  · intro h
    have e : (⟨x, |y|⟩ : ℂ) = (starRingEnd ℂ) ⟨x, y⟩ := by
      rw [abs_of_neg h]; rfl
    rw [e, Complex.arg_conj, ite_eq_right, neg_neg]
    intro h'
    exact absurd (Complex.arg_eq_pi_iff.1 h').2 h.ne

theorem abs_int_pos {n : ℤ} (hn : n ≠ 0) : 0 < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)

theorem rootA_bounds (x y : ℝ) {n : ℤ} (hn : n ≠ 0) : 0 ≤ rootA x y n ∧ rootA x y n ≤ Real.pi := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have h2 := arg_abs_nonneg x y
  exact ⟨div_nonneg h2 (abs_nonneg _), (div_le_self h2 h1).trans (Complex.arg_le_pi _)⟩

/-- **The parts of the root.** -/
theorem root_polar {x y : ℝ} (hz : ¬ (x = 0 ∧ y = 0)) {n : ℤ} (hn : n ≠ 0) :
    (crootC ⟨x, y⟩ n).re = rootR x y n * Real.cos (rootA x y n) ∧
      |(crootC ⟨x, y⟩ n).im| = rootR x y n * Real.sin (rootA x y n) ∧
      ((0 ≤ y ∧ 0 < n ∨ y < 0 ∧ n < 0) → 0 ≤ (crootC ⟨x, y⟩ n).im) ∧
      ((0 ≤ y ∧ n < 0 ∨ y < 0 ∧ 0 < n) → (crootC ⟨x, y⟩ n).im ≤ 0) := by
  have hz0 : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => hz ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have e : ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hr : crootC ⟨x, y⟩ n = Complex.exp (Complex.log ⟨x, y⟩ * (((n : ℝ)⁻¹ : ℝ) : ℂ)) := by
    unfold crootC; rw [Complex.cpow_def_of_ne_zero hz0, e]
  have h1 : (Complex.log ⟨x, y⟩ * (((n : ℝ)⁻¹ : ℝ) : ℂ)).re = Real.log (norm x y) / n := by
    rw [Complex.re_mul_ofReal, Complex.log_re, norm_eq, div_eq_mul_inv]
  have h2 : (Complex.log ⟨x, y⟩ * (((n : ℝ)⁻¹ : ℝ) : ℂ)).im = Complex.arg ⟨x, y⟩ / n := by
    rw [Complex.im_mul_ofReal, Complex.log_im, div_eq_mul_inv]
  obtain ⟨a1, a2⟩ := rootA_bounds x y hn
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi a1 a2
  have hE : 0 < rootR x y n := Real.exp_pos _
  have hp := mul_nonneg hE.le hs
  have hR : Real.exp (Real.log (norm x y) / n) = rootR x y n := rfl
  rw [hr, Complex.exp_re, Complex.exp_im, h1, h2, hR]
  generalize rootR x y n = R at hE hp ⊢
  -- the argument is `±rootA`
  have hpos : (0 ≤ y ∧ 0 < n ∨ y < 0 ∧ n < 0) → Complex.arg ⟨x, y⟩ / n = rootA x y n := by
    unfold rootA
    rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · rw [(arg_abs_eq x y).1 h, abs_of_pos (Int.cast_pos.2 h')]
    · rw [(arg_abs_eq x y).2 h, abs_of_neg (Int.cast_lt_zero.2 h'), neg_div, div_neg]
  have hneg : (0 ≤ y ∧ n < 0 ∨ y < 0 ∧ 0 < n) → Complex.arg ⟨x, y⟩ / n = -rootA x y n := by
    unfold rootA
    rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · rw [(arg_abs_eq x y).1 h, abs_of_neg (Int.cast_lt_zero.2 h'), div_neg, neg_neg]
    · rw [(arg_abs_eq x y).2 h, abs_of_pos (Int.cast_pos.2 h'), neg_div]
  have hc : (0 ≤ y ∧ 0 < n ∨ y < 0 ∧ n < 0) ∨ (0 ≤ y ∧ n < 0 ∨ y < 0 ∧ 0 < n) := by
    rcases lt_or_ge y 0 with h | h <;> rcases lt_or_gt_of_ne hn with h' | h'
    exacts [.inl (.inr ⟨h, h'⟩), .inr (.inr ⟨h, h'⟩), .inr (.inl ⟨h, h'⟩), .inl (.inl ⟨h, h'⟩)]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rcases hc with h | h
    · rw [hpos h]
    · rw [hneg h, Real.cos_neg]
  · rcases hc with h | h
    · rw [hpos h, abs_of_nonneg hp]
    · rw [hneg h, Real.sin_neg, mul_neg, abs_neg, abs_of_nonneg hp]
  · rw [hpos h]; exact hp
  · rw [hneg h, Real.sin_neg, mul_neg]; exact neg_nonpos.2 hp

/-- `1/z`. -/
theorem root_neg_one (x y : ℝ) : (crootC ⟨x, y⟩ (-1)).re = x / (x * x + y * y) ∧
    |(crootC ⟨x, y⟩ (-1)).im| = |y| / (x * x + y * y) := by
  have e : crootC ⟨x, y⟩ (-1) = (⟨x, y⟩ : ℂ)⁻¹ := by
    unfold crootC
    rw [show ((-1 : ℤ) : ℂ)⁻¹ = -1 by norm_num, Complex.cpow_neg_one]
  rw [e, Complex.inv_re, Complex.inv_im, Complex.normSq_mk, abs_div, abs_neg,
    abs_of_nonneg (add_nonneg (mul_self_nonneg x) (mul_self_nonneg y))]
  exact ⟨rfl, rfl⟩

/-- `1/√z`. -/
theorem root_neg_two (x y : ℝ) : (crootC ⟨x, y⟩ (-2)).re = sqRe x y / norm x y ∧
    |(crootC ⟨x, y⟩ (-2)).im| = sqIm x y / norm x y := by
  have e : crootC ⟨x, y⟩ (-2) = (csqrtC ⟨x, y⟩)⁻¹ := by
    unfold crootC csqrtC
    rw [show ((-2 : ℤ) : ℂ)⁻¹ = -(2⁻¹) by norm_num, Complex.cpow_neg]
  have hn : Complex.normSq (csqrtC ⟨x, y⟩) = norm x y := by
    rw [Complex.normSq_eq_norm_sq, sq, ← norm_mul, csqrtC_sq, norm_eq]
  rw [e, Complex.inv_re, Complex.inv_im, hn, abs_div, abs_neg, csqrtC_re, csqrtC_abs_im,
    abs_of_nonneg (norm_nonneg' x y)]
  exact ⟨rfl, rfl⟩

/-! ## Perturbations of the argument -/

theorem cos_pert {a p k : ℝ} (hk : 0 ≤ k) (h0 : 0 ≤ p) (h1 : p ≤ Real.pi / 3)
    (h : |a - p| ≤ k * p) : |Real.cos a - Real.cos p| ≤ 3 * k * |Real.cos p| ∧
      1 / 2 ≤ Real.cos p := by
  have hc : 1 / 2 ≤ Real.cos p := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith only [Real.pi_pos]) h1
  refine ⟨?_, hc⟩
  rw [show |Real.cos p| = Real.cos p from abs_of_pos (by linarith only [hc])]
  have h2 := Real.abs_cos_sub_cos_le a p
  have h3 : p ≤ 3 / 2 := by linarith only [h1, Real.pi_lt_d2]
  have h4 := mul_le_mul_of_nonneg_left h3 hk
  have h5 := mul_le_mul_of_nonneg_left hc hk
  linarith only [h2, h, h4, h5]

theorem sin_ge_half {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ Real.pi / 3) : p / 2 ≤ Real.sin p := by
  refine le_trans ?_ (Real.mul_le_sin h0 (by linarith only [h1, Real.pi_pos]))
  have : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_le_four]
  have := mul_le_mul_of_nonneg_right this h0
  linarith only [this]

theorem sin_pert {a p k : ℝ} (hk : 0 ≤ k) (h0 : 0 ≤ p) (h1 : p ≤ Real.pi / 3)
    (h : |a - p| ≤ k * p) : |Real.sin a - Real.sin p| ≤ 2 * k * |Real.sin p| := by
  have hs := sin_ge_half h0 h1
  rw [show |Real.sin p| = Real.sin p from abs_of_nonneg (by linarith only [hs, h0])]
  have h2 := Real.abs_sin_sub_sin_le a p
  have h5 := mul_le_mul_of_nonneg_left hs hk
  linarith only [h2, h, h5]

theorem exp_pert {a t d : ℝ} (hd : d ≤ 1) (h : |a - t| ≤ d) :
    |Real.exp a - Real.exp t| ≤ 2 * d * |Real.exp t| := by
  have h1 := Real.abs_exp_sub_one_le (h.trans hd)
  rw [show Real.exp a - Real.exp t = (Real.exp (a - t) - 1) * Real.exp t by
    rw [sub_mul, ← Real.exp_add]; ring_nf, abs_mul]
  exact mul_le_mul_of_nonneg_right (h1.trans (by linarith only [h])) (abs_nonneg _)

end Mathri.Complex
