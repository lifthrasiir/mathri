/-
The promises of the complex reciprocal square root (`crsqrtf`, `crsqrt`; the names are reserved by
C23, 7.33.1): `1/√z` with the principal square root (`crsqrtC`).

Each part of the result is within `2^p` ulp of the part of the exact value at every finite nonzero
argument. The cut is that of the square root, the negative real axis, where the sign of a zero
imaginary part says the side. C has no table of special values for it. They follow from those of
`csqrt` (ISO C23, G.6.4.2) and of the real `rsqrt` (F.10.4.9): the origin is a pole, with the value
`+∞` and the divide-by-zero flag, and an infinity, where the square root is infinite, gives a zero.
The function has the symmetry `crsqrt(conj z) = conj(crsqrt z)`.
-/
module

public import Mathri.Complex.Sqrt.Sign

@[expose] public section

namespace Mathri.Complex.Rsqrt

open FloatLib.Floats

/-- `1/√z`. -/
noncomputable def crsqrtC (z : ℂ) : ℂ := (csqrtC z)⁻¹

/-- The special values of `crsqrtf` (`f x y` on `x + iy`), in order:
* `±0 ± i0`: `+∞ ∓ i0`;
* `y = ±0`: the imaginary part is `-y` for `x > 0`, and the real part `+0` for `x < 0`;
* an infinite part, the other NaN included: `+0 - i0`, the imaginary part with the sign of `-y`;
* otherwise a NaN gives NaN in both parts. -/
def CrsqrtEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, F32.Fin32 x → F32.val x = 0 → F32.Fin32 y → F32.val y = 0 → f x y = (F32.inf32, -y)) ∧
  (∀ x y, F32.Fin32 x → F32.Fin32 y → F32.val y = 0 →
    (0 < F32.val x → (f x y).2 = -y) ∧ (F32.val x < 0 → (f x y).1 = F32.zero32)) ∧
  (∀ x y, Inf32 x ∨ Inf32 y → f x y = (F32.zero32, -sg32 y F32.zero32)) ∧
  (∀ x y, ¬ Inf32 x → ¬ Inf32 y → NaN32 x ∨ NaN32 y → NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- The promise of `crsqrtf` at `2^p` ulp. -/
def CrsqrtSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → ¬ (F32.val x = 0 ∧ F32.val y = 0) →
    CClose32 (f x y) (sideIm (crsqrtC (c32 (x, y))) (F32.val y) (!neg32 y)) p) ∧
  CrsqrtEnds32 f

/-- The special values of `crsqrt`, as those of `crsqrtf` (`CrsqrtEnds32`). -/
def CrsqrtEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, F64.Fin64 x → F64.val x = 0 → F64.Fin64 y → F64.val y = 0 → f x y = (F64.inf64, -y)) ∧
  (∀ x y, F64.Fin64 x → F64.Fin64 y → F64.val y = 0 →
    (0 < F64.val x → (f x y).2 = -y) ∧ (F64.val x < 0 → (f x y).1 = F64.zero64)) ∧
  (∀ x y, Inf64 x ∨ Inf64 y → f x y = (F64.zero64, -sg64 y F64.zero64)) ∧
  (∀ x y, ¬ Inf64 x → ¬ Inf64 y → NaN64 x ∨ NaN64 y → NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The promise of `crsqrt` at `2^p` ulp. -/
def CrsqrtSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → ¬ (F64.val x = 0 ∧ F64.val y = 0) →
    CClose64 (f x y) (sideIm (crsqrtC (c64 (x, y))) (F64.val y) (!neg64 y)) p) ∧
  CrsqrtEnds64 f

/-! ## The parts -/

theorem crsqrtC_re (u v : ℝ) :
    (crsqrtC ⟨u, v⟩).re = sqRe u v / (sqRe u v * sqRe u v + sqIm u v * sqIm u v) := by
  unfold crsqrtC
  rw [Complex.inv_re, Complex.normSq_apply, csqrtC_re, ← csqrtC_abs_im, abs_mul_abs_self]

theorem crsqrtC_abs_im (u v : ℝ) :
    |(crsqrtC ⟨u, v⟩).im| = sqIm u v / (sqRe u v * sqRe u v + sqIm u v * sqIm u v) := by
  unfold crsqrtC
  rw [Complex.inv_im, Complex.normSq_apply, csqrtC_re, ← csqrtC_abs_im, abs_mul_abs_self, abs_div,
    abs_neg, abs_of_nonneg (a := sqRe u v * sqRe u v + _)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]

theorem crsqrtC_im_sign (u v : ℝ) :
    (0 < v → (crsqrtC ⟨u, v⟩).im ≤ 0) ∧ (v < 0 → 0 ≤ (crsqrtC ⟨u, v⟩).im) := by
  unfold crsqrtC
  rw [Complex.inv_im]
  exact ⟨fun h => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (csqrtC_im_nonneg h.le))
    (Complex.normSq_nonneg _), fun h => div_nonneg (neg_nonneg.2 (csqrtC_im_nonpos h))
    (Complex.normSq_nonneg _)⟩

/-- `|√z|² ≠ 0` off the origin. -/
theorem den_ne {u v : ℝ} (h : ¬ (u = 0 ∧ v = 0)) :
    sqRe u v * sqRe u v + sqIm u v * sqIm u v ≠ 0 := by
  have hb : 0 < sqBig u v := lt_of_le_of_ne (sqBig_nonneg u v) fun h' => h (sqBig_eq_zero h'.symm)
  have hb' := mul_pos hb hb
  unfold sqRe sqIm
  split_ifs
  · exact (add_pos_of_nonneg_of_pos (mul_self_nonneg _) hb').ne'
  · exact (add_pos_of_pos_of_nonneg hb' (mul_self_nonneg _)).ne'

end Mathri.Complex.Rsqrt
