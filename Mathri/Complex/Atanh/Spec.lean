/-
The promises of `catanh` and `catanhf`: each part within `2^p` ulp of that of the principal
`atanh (x + iy)` (`Mathri.Complex.Atanh.atanhC`) on every pair of finite inputs off the cuts, and the
conventions of ISO C Annex G (G.6.2.3) elsewhere.

On the cuts (`y = ±0`, `|x| > 1`) the sign bit of `y` says the side, so the imaginary part is `±π/2`
with that sign. At the poles `±1` the real part is `±∞` with *divide-by-zero*. An infinite part of the
argument gives a zero with the sign bit of `x` and `±π/2` with that of `y` (NaN for a NaN `y`). A NaN
gives NaN in both parts, but a zero `x` stays.
-/
module

public import Mathri.Complex.Word
public import Mathri.Complex.Atanh.Real

@[expose] public section

namespace Mathri.Complex.Atanh

open FloatLib.Floats

/-- `±π/2` with the sign bit of `y`. -/
noncomputable def halfPi32 (y : Binary32) : ℝ :=
  if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y then -(Real.pi / 2) else Real.pi / 2

/-- `±0` with the sign bit of `x`. -/
def bitZero32 (x : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then 0x80000000 else 0)

/-- The promise of `catanhf` at `2^p` ulp. -/
structure Spec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → ¬ (1 ≤ |F32.val x| ∧ F32.val y = 0) →
    CClose32 (f x y) (atanhC (c32 (x, y))) p
  /-- On the cuts: the side is the sign bit of `y = ±0`. -/
  cut : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → 1 < |F32.val x| → F32.val y = 0 →
    Close32 (f x y).1 (atanhC (c32 (x, y))).re p ∧ Close32 (f x y).2 (halfPi32 y) p
  /-- The poles `±1`. -/
  pole : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val x| = 1 → F32.val y = 0 →
    (f x y).1 = infOf32 (F32.val x) ∧ (f x y).2 = y
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary32, F32.Fin32 x → F32.val x = 0 → (f x y).1 = x
  zeroIm : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val x| ≤ 1 → F32.val y = 0 →
    (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary32, Inf32 x ∨ Inf32 y → (f x y).1 = bitZero32 x ∧
    (¬ NaN32 y → Close32 (f x y).2 (halfPi32 y) p) ∧ (NaN32 y → NaN32 (f x y).2)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary32, ¬ Inf32 x → ¬ Inf32 y → NaN32 x ∨ NaN32 y →
    (¬ (F32.Fin32 x ∧ F32.val x = 0) → NaN32 (f x y).1) ∧ NaN32 (f x y).2

theorem Spec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ} (h : Spec32 f m)
    (hmn : m ≤ n) : Spec32 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := ((h.cut x y hx hy h1 h0).imp (·.mono hmn) (·.mono hmn))
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf x y hi := (h.inf x y hi).imp_right (.imp_left fun k hy => (k hy).mono hmn)
  nan := h.nan

/-- `±π/2` with the sign bit of `y`. -/
noncomputable def halfPi64 (y : Binary64) : ℝ :=
  if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits y then -(Real.pi / 2) else Real.pi / 2

/-- `±0` with the sign bit of `x`. -/
def bitZero64 (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then 0x8000000000000000 else 0)

/-- The promise of `catanh` at `2^p` ulp. -/
structure Spec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop where
  /-- Off the cuts. -/
  main : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → ¬ (1 ≤ |F64.val x| ∧ F64.val y = 0) →
    CClose64 (f x y) (atanhC (c64 (x, y))) p
  /-- On the cuts: the side is the sign bit of `y = ±0`. -/
  cut : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → 1 < |F64.val x| → F64.val y = 0 →
    F64.Close64 (f x y).1 (atanhC (c64 (x, y))).re p ∧ F64.Close64 (f x y).2 (halfPi64 y) p
  /-- The poles `±1`. -/
  pole : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val x| = 1 → F64.val y = 0 →
    (f x y).1 = F64.infOf64 (F64.val x) ∧ (f x y).2 = y
  /-- A zero part keeps its sign. -/
  zeroRe : ∀ x y : Binary64, F64.Fin64 x → F64.val x = 0 → (f x y).1 = x
  zeroIm : ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val x| ≤ 1 → F64.val y = 0 →
    (f x y).2 = y
  /-- An infinite part. -/
  inf : ∀ x y : Binary64, Inf64 x ∨ Inf64 y → (f x y).1 = bitZero64 x ∧
    (¬ NaN64 y → F64.Close64 (f x y).2 (halfPi64 y) p) ∧ (NaN64 y → NaN64 (f x y).2)
  /-- A NaN with no infinite part. -/
  nan : ∀ x y : Binary64, ¬ Inf64 x → ¬ Inf64 y → NaN64 x ∨ NaN64 y →
    (¬ (F64.Fin64 x ∧ F64.val x = 0) → NaN64 (f x y).1) ∧ NaN64 (f x y).2

theorem Spec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ} (h : Spec64 f m)
    (hmn : m ≤ n) : Spec64 f n where
  main x y hx hy hc := (h.main x y hx hy hc).mono hmn
  cut x y hx hy h1 h0 := ((h.cut x y hx hy h1 h0).imp (·.mono hmn) (·.mono hmn))
  pole := h.pole
  zeroRe := h.zeroRe
  zeroIm := h.zeroIm
  inf x y hi := (h.inf x y hi).imp_right (.imp_left fun k hy => (k hy).mono hmn)
  nan := h.nan

end Mathri.Complex.Atanh
