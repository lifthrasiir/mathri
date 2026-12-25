/-
The promises of `catanpi` and `catanpif`: each part within `2^p` ulp of that of `atan (x + iy) / π`,
with Mathlib's `Complex.arctan`, on every pair of finite inputs off the cuts.

No standard gives the special values of these functions. They are those of `catan` (ISO C, through
`catan z = -i catanh (iz)`: `Mathri.Complex.Atan.Spec`) divided by `π`: `±1/2`, exactly, for `±π/2`, as
the real `atanPi` has (IEEE 754-2019, 9.2).
-/
module

public import Mathri.Complex.Atan.Spec

@[expose] public section

namespace Mathri.Complex.Atanpi

open FloatLib.Floats

theorem div_pi (z : ℂ) : (z / Real.pi).re = z.re / Real.pi ∧ (z / Real.pi).im = z.im / Real.pi :=
  ⟨Complex.div_ofReal_re _ _, Complex.div_ofReal_im _ _⟩

/-- `±1/2` with the sign bit of `y`. -/
def half32 (y : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y then 0xbf000000 else 0x3f000000)

/-- The promise of `catanpif` at `2^p` ulp, for `f x y` the parts of `atanh (x + iy) / π`, those
of `atan (y + ix) / π` exchanged. -/
structure AtanhSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → ¬ (1 ≤ |F32.val x| ∧ F32.val y = 0) →
    CClose32 (f x y) (Atanh.atanhC (c32 (x, y)) / Real.pi) p
  /-- On the cuts: the side is the sign bit of `y = ±0`. -/
  cut : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → 1 < |F32.val x| → F32.val y = 0 →
    Close32 (f x y).1 ((Atanh.atanhC (c32 (x, y))).re / Real.pi) p ∧ (f x y).2 = half32 y
  /-- The poles `±1`. -/
  pole : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val x| = 1 → F32.val y = 0 →
    (f x y).1 = infOf32 (F32.val x) ∧ (f x y).2 = y
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary32, F32.Fin32 x → F32.val x = 0 → (f x y).1 = x
  zeroIm : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val x| ≤ 1 → F32.val y = 0 →
    (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary32, Inf32 x ∨ Inf32 y → (f x y).1 = Atanh.bitZero32 x ∧
    (¬ NaN32 y → (f x y).2 = half32 y) ∧ (NaN32 y → NaN32 (f x y).2)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary32, ¬ Inf32 x → ¬ Inf32 y → NaN32 x ∨ NaN32 y →
    (¬ (F32.Fin32 x ∧ F32.val x = 0) → NaN32 (f x y).1) ∧ NaN32 (f x y).2

theorem AtanhSpec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ} (h : AtanhSpec32 f m)
    (hmn : m ≤ n) : AtanhSpec32 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := (h.cut x y hx hy h1 h0).imp_left (·.mono hmn)
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf := h.inf
  nan := h.nan

/-- The promise of `catanpif` at `2^p` ulp. -/
structure Spec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → ¬ (1 ≤ |F32.val y| ∧ F32.val x = 0) →
    CClose32 (f x y) (Complex.arctan (c32 (x, y)) / Real.pi) p
  /-- On the cuts: the side is the sign bit of `x = ±0`. -/
  cut : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → 1 < |F32.val y| → F32.val x = 0 →
    (f x y).1 = half32 x ∧ Close32 (f x y).2 ((Complex.arctan (c32 (x, y))).im / Real.pi) p
  /-- The poles `±i`. -/
  pole : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val y| = 1 → F32.val x = 0 →
    (f x y).1 = x ∧ (f x y).2 = infOf32 (F32.val y)
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val y| ≤ 1 → F32.val x = 0 →
    (f x y).1 = x
  zeroIm : ∀ x y : Binary32, F32.Fin32 y → F32.val y = 0 → (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary32, Inf32 x ∨ Inf32 y → (f x y).2 = Atanh.bitZero32 y ∧
    (¬ NaN32 x → (f x y).1 = half32 x) ∧ (NaN32 x → NaN32 (f x y).1)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary32, ¬ Inf32 x → ¬ Inf32 y → NaN32 x ∨ NaN32 y →
    (¬ (F32.Fin32 y ∧ F32.val y = 0) → NaN32 (f x y).2) ∧ NaN32 (f x y).1

theorem Spec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ} (h : Spec32 f m)
    (hmn : m ≤ n) : Spec32 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := (h.cut x y hx hy h1 h0).imp_right (·.mono hmn)
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf := h.inf
  nan := h.nan

/-- From `atanh` to `atan`. -/
theorem Spec32.of_atanh {f : Binary32 → Binary32 → Binary32 × Binary32} {p : ℤ}
    (h : AtanhSpec32 f p) : Spec32 (fun x y => (f y x).swap) p where
  main x y hx hy hc := by
    have := h.main y x hy hx hc
    unfold CClose32 at this ⊢
    rw [(div_pi _).1, (div_pi _).2] at this ⊢
    exact ⟨by rw [c32, Atan.arctan_re hc]; exact this.2,
      by rw [c32, Atan.arctan_im]; exact this.1⟩
  cut x y hx hy h1 h0 := by
    have := h.cut y x hy hx h1 h0
    exact ⟨this.2, by rw [c32, Atan.arctan_im]; exact this.1⟩
  pole x y hx hy h1 h0 := (h.pole y x hy hx h1 h0).symm
  zeroRe x y hx hy h1 h0 := h.zeroIm y x hy hx h1 h0
  zeroIm x y hy h0 := h.zeroRe y x hy h0
  inf x y hi := h.inf y x hi.symm
  nan x y hx hy hn := h.nan y x hy hx hn.symm

/-- `±1/2` with the sign bit of `y`. -/
def half64 (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits y then 0xbfe0000000000000 else 0x3fe0000000000000)

/-- The promise of `catanpi` at `2^p` ulp, for `f x y` the parts of `atanh (x + iy) / π`, those
of `atan (y + ix) / π` exchanged. -/
structure AtanhSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → ¬ (1 ≤ |F64.val x| ∧ F64.val y = 0) →
    CClose64 (f x y) (Atanh.atanhC (c64 (x, y)) / Real.pi) p
  /-- On the cuts: the side is the sign bit of `y = ±0`. -/
  cut : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → 1 < |F64.val x| → F64.val y = 0 →
    F64.Close64 (f x y).1 ((Atanh.atanhC (c64 (x, y))).re / Real.pi) p ∧ (f x y).2 = half64 y
  /-- The poles `±1`. -/
  pole : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val x| = 1 → F64.val y = 0 →
    (f x y).1 = F64.infOf64 (F64.val x) ∧ (f x y).2 = y
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary64, F64.Fin64 x → F64.val x = 0 → (f x y).1 = x
  zeroIm : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val x| ≤ 1 → F64.val y = 0 →
    (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary64, Inf64 x ∨ Inf64 y → (f x y).1 = Atanh.bitZero64 x ∧
    (¬ NaN64 y → (f x y).2 = half64 y) ∧ (NaN64 y → NaN64 (f x y).2)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary64, ¬ Inf64 x → ¬ Inf64 y → NaN64 x ∨ NaN64 y →
    (¬ (F64.Fin64 x ∧ F64.val x = 0) → NaN64 (f x y).1) ∧ NaN64 (f x y).2

theorem AtanhSpec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ} (h : AtanhSpec64 f m)
    (hmn : m ≤ n) : AtanhSpec64 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := (h.cut x y hx hy h1 h0).imp_left (·.mono hmn)
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf := h.inf
  nan := h.nan

/-- The promise of `catanpi` at `2^p` ulp. -/
structure Spec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → ¬ (1 ≤ |F64.val y| ∧ F64.val x = 0) →
    CClose64 (f x y) (Complex.arctan (c64 (x, y)) / Real.pi) p
  /-- On the cuts: the side is the sign bit of `x = ±0`. -/
  cut : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → 1 < |F64.val y| → F64.val x = 0 →
    (f x y).1 = half64 x ∧ F64.Close64 (f x y).2 ((Complex.arctan (c64 (x, y))).im / Real.pi) p
  /-- The poles `±i`. -/
  pole : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val y| = 1 → F64.val x = 0 →
    (f x y).1 = x ∧ (f x y).2 = F64.infOf64 (F64.val y)
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val y| ≤ 1 → F64.val x = 0 →
    (f x y).1 = x
  zeroIm : ∀ x y : Binary64, F64.Fin64 y → F64.val y = 0 → (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary64, Inf64 x ∨ Inf64 y → (f x y).2 = Atanh.bitZero64 y ∧
    (¬ NaN64 x → (f x y).1 = half64 x) ∧ (NaN64 x → NaN64 (f x y).1)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary64, ¬ Inf64 x → ¬ Inf64 y → NaN64 x ∨ NaN64 y →
    (¬ (F64.Fin64 y ∧ F64.val y = 0) → NaN64 (f x y).2) ∧ NaN64 (f x y).1

theorem Spec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ} (h : Spec64 f m)
    (hmn : m ≤ n) : Spec64 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := (h.cut x y hx hy h1 h0).imp_right (·.mono hmn)
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf := h.inf
  nan := h.nan

/-- From `atanh` to `atan`. -/
theorem Spec64.of_atanh {f : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (h : AtanhSpec64 f p) : Spec64 (fun x y => (f y x).swap) p where
  main x y hx hy hc := by
    have := h.main y x hy hx hc
    unfold CClose64 at this ⊢
    rw [(div_pi _).1, (div_pi _).2] at this ⊢
    exact ⟨by rw [c64, Atan.arctan_re hc]; exact this.2,
      by rw [c64, Atan.arctan_im]; exact this.1⟩
  cut x y hx hy h1 h0 := by
    have := h.cut y x hy hx h1 h0
    exact ⟨this.2, by rw [c64, Atan.arctan_im]; exact this.1⟩
  pole x y hx hy h1 h0 := (h.pole y x hy hx h1 h0).symm
  zeroRe x y hx hy h1 h0 := h.zeroIm y x hy hx h1 h0
  zeroIm x y hy h0 := h.zeroRe y x hy h0
  inf x y hi := h.inf y x hi.symm
  nan x y hx hy hn := h.nan y x hy hx hn.symm

end Mathri.Complex.Atanpi
