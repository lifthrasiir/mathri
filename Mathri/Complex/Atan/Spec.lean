/-
The promises of `catan` and `catanf`: each part within `2^p` ulp of that of Mathlib's
`Complex.arctan (x + iy)` on every pair of finite inputs off the cuts, and elsewhere what ISO C
defines by `catan z = -i catanh (iz)`: the parts of `catan (x + iy)` are those of `catanh (y + ix)`
exchanged (`catanh` is odd and commutes with conjugation).

On the cuts (`x = ±0`, `|y| > 1`) the sign bit of `x` says the side; `±i` are the poles.
-/
module

public import Mathri.Complex.Atanh.Spec

@[expose] public section

namespace Mathri.Complex.Atan

open FloatLib.Floats

private theorem arctan_eq' (x y : ℝ) : Complex.arctan ⟨x, y⟩ =
    ⟨(Atanh.atanhC ⟨-y, x⟩).im, -(Atanh.atanhC ⟨-y, x⟩).re⟩ := by
  rw [Atanh.arctan_eq, show Complex.I * (⟨x, y⟩ : ℂ) = ⟨-y, x⟩ by apply Complex.ext <;> simp]
  apply Complex.ext <;> simp

private theorem atanh_one (x : ℝ) (h : |x| = 1) : (Atanh.atanhC ⟨x, 0⟩).re = 0 := by
  have e : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
  unfold Atanh.atanhC
  rcases (abs_eq zero_le_one).1 h with rfl | rfl <;> rw [e] <;> norm_num

/-- The imaginary part of `atan (x + iy)` is the real part of `atanh (y + ix)`. -/
theorem arctan_im (x y : ℝ) :
    (Complex.arctan ⟨x, y⟩).im = (Atanh.atanhC ⟨y, x⟩).re := by
  rw [arctan_eq']
  change -(Atanh.atanhC ⟨-y, x⟩).re = _
  by_cases h : |y| = 1 ∧ x = 0
  · obtain ⟨h1, rfl⟩ := h
    rw [atanh_one y h1, atanh_one (-y) (by rwa [abs_neg]), neg_zero]
  · rw [Atanh.atanhC_re h, Atanh.atanhC_re (by rwa [abs_neg]), Atanh.reA, Atanh.reA, Atanh.qA,
      Atanh.qA, abs_neg]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [ite_eq_right (by linarith only [hy]), ite_eq_left hy]; ring
    · simp
    · rw [ite_eq_left (by linarith only [hy]), ite_eq_right (not_lt.2 hy.le)]; ring

/-- Off the cuts the real part is the imaginary part of `atanh (y + ix)`. -/
theorem arctan_re {x y : ℝ} (h : ¬ (1 ≤ |y| ∧ x = 0)) :
    (Complex.arctan ⟨x, y⟩).re = (Atanh.atanhC ⟨y, x⟩).im := by
  rw [arctan_eq']
  change (Atanh.atanhC ⟨-y, x⟩).im = _
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Atanh.atanhC_im_neg hx, Atanh.atanhC_im_neg hx, abs_neg]
  · have hy : |y| < 1 := by by_contra hy; exact h ⟨not_lt.1 hy, rfl⟩
    rw [Atanh.atanhC_im_zero hy, Atanh.atanhC_im_zero (by rwa [abs_neg])]
  · rw [Atanh.atanhC_im hx, Atanh.atanhC_im hx, abs_neg]

/-- The promise of `catanf` at `2^p` ulp. -/
structure Spec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → ¬ (1 ≤ |F32.val y| ∧ F32.val x = 0) →
    CClose32 (f x y) (Complex.arctan (c32 (x, y))) p
  /-- On the cuts: the side is the sign bit of `x = ±0`. -/
  cut : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → 1 < |F32.val y| → F32.val x = 0 →
    Close32 (f x y).1 (Atanh.halfPi32 x) p ∧ Close32 (f x y).2 (Complex.arctan (c32 (x, y))).im p
  /-- The poles `±i`. -/
  pole : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val y| = 1 → F32.val x = 0 →
    (f x y).1 = x ∧ (f x y).2 = infOf32 (F32.val y)
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val y| ≤ 1 → F32.val x = 0 →
    (f x y).1 = x
  zeroIm : ∀ x y : Binary32, F32.Fin32 y → F32.val y = 0 → (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary32, Inf32 x ∨ Inf32 y → (f x y).2 = Atanh.bitZero32 y ∧
    (¬ NaN32 x → Close32 (f x y).1 (Atanh.halfPi32 x) p) ∧ (NaN32 x → NaN32 (f x y).1)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary32, ¬ Inf32 x → ¬ Inf32 y → NaN32 x ∨ NaN32 y →
    (¬ (F32.Fin32 y ∧ F32.val y = 0) → NaN32 (f x y).2) ∧ NaN32 (f x y).1

theorem Spec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ} (h : Spec32 f m)
    (hmn : m ≤ n) : Spec32 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := ((h.cut x y hx hy h1 h0).imp (·.mono hmn) (·.mono hmn))
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf x y hi := (h.inf x y hi).imp_right (.imp_left fun k hy => (k hy).mono hmn)
  nan := h.nan

/-- From `catanhf` to `catanf`. -/
theorem Spec32.of_atanh {f : Binary32 → Binary32 → Binary32 × Binary32} {p : ℤ}
    (h : Atanh.Spec32 f p) : Spec32 (fun x y => (f y x).swap) p where
  main x y hx hy hc := by
    have := h.main y x hy hx hc
    exact ⟨by rw [c32, arctan_re hc]; exact this.2, by rw [c32, arctan_im]; exact this.1⟩
  cut x y hx hy h1 h0 := by
    have := h.cut y x hy hx h1 h0
    exact ⟨this.2, by rw [c32, arctan_im]; exact this.1⟩
  pole x y hx hy h1 h0 := (h.pole y x hy hx h1 h0).symm
  zeroRe x y hx hy h1 h0 := h.zeroIm y x hy hx h1 h0
  zeroIm x y hy h0 := h.zeroRe y x hy h0
  inf x y hi := h.inf y x hi.symm
  nan x y hx hy hn := h.nan y x hy hx hn.symm

/-- The promise of `catan` at `2^p` ulp. -/
structure Spec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → ¬ (1 ≤ |F64.val y| ∧ F64.val x = 0) →
    CClose64 (f x y) (Complex.arctan (c64 (x, y))) p
  /-- On the cuts: the side is the sign bit of `x = ±0`. -/
  cut : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → 1 < |F64.val y| → F64.val x = 0 →
    F64.Close64 (f x y).1 (Atanh.halfPi64 x) p ∧ F64.Close64 (f x y).2 (Complex.arctan (c64 (x, y))).im p
  /-- The poles `±i`. -/
  pole : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val y| = 1 → F64.val x = 0 →
    (f x y).1 = x ∧ (f x y).2 = F64.infOf64 (F64.val y)
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val y| ≤ 1 → F64.val x = 0 →
    (f x y).1 = x
  zeroIm : ∀ x y : Binary64, F64.Fin64 y → F64.val y = 0 → (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary64, Inf64 x ∨ Inf64 y → (f x y).2 = Atanh.bitZero64 y ∧
    (¬ NaN64 x → F64.Close64 (f x y).1 (Atanh.halfPi64 x) p) ∧ (NaN64 x → NaN64 (f x y).1)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary64, ¬ Inf64 x → ¬ Inf64 y → NaN64 x ∨ NaN64 y →
    (¬ (F64.Fin64 y ∧ F64.val y = 0) → NaN64 (f x y).2) ∧ NaN64 (f x y).1

theorem Spec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ} (h : Spec64 f m)
    (hmn : m ≤ n) : Spec64 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := ((h.cut x y hx hy h1 h0).imp (·.mono hmn) (·.mono hmn))
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf x y hi := (h.inf x y hi).imp_right (.imp_left fun k hy => (k hy).mono hmn)
  nan := h.nan

/-- From `catanh` to `catan`. -/
theorem Spec64.of_atanh {f : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (h : Atanh.Spec64 f p) : Spec64 (fun x y => (f y x).swap) p where
  main x y hx hy hc := by
    have := h.main y x hy hx hc
    exact ⟨by rw [c64, arctan_re hc]; exact this.2, by rw [c64, arctan_im]; exact this.1⟩
  cut x y hx hy h1 h0 := by
    have := h.cut y x hy hx h1 h0
    exact ⟨this.2, by rw [c64, arctan_im]; exact this.1⟩
  pole x y hx hy h1 h0 := (h.pole y x hy hx h1 h0).symm
  zeroRe x y hx hy h1 h0 := h.zeroIm y x hy hx h1 h0
  zeroIm x y hy h0 := h.zeroRe y x hy h0
  inf x y hi := h.inf y x hi.symm
  nan x y hx hy hn := h.nan y x hy hx hn.symm

end Mathri.Complex.Atan
