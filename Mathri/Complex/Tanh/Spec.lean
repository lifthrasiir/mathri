/-
The promises of `ctanh` and `ctanhf`: each part within `2^p` ulp of that of `tanh (x + iy)`, on
every pair of finite inputs (no binary32 or binary64 is an odd multiple of `π/2`, so there is no
pole), and the special values of ISO C Annex G (G.6.2.6).

`ctanh` is odd and commutes with conjugation, so a zero part of the argument (`±0`) gives the same
zero in that part of the result. An infinite `x` gives `±1` and a zero whose sign is that of
`sin 2y` (`+0` for a `y` that is no finite number, where Annex G leaves it unspecified). A NaN, or
an infinite `y`, gives NaN in every part but the zero part of the argument.
-/
module

public import Mathri.Complex.Word

@[expose] public section

namespace Mathri.Complex.Tanh

open FloatLib.Floats

/-- `ctanhf` on zeros, infinities and NaN. -/
def Ends32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y : Binary32, F32.Fin32 x → F32.val x = 0 → (f x y).1 = x) ∧
  (∀ x y : Binary32, F32.Fin32 y → F32.val y = 0 → (f x y).2 = y) ∧
  -- `y` infinite or NaN
  (∀ x y : Binary32, F32.Fin32 x → ¬ F32.Fin32 y →
    (F32.val x ≠ 0 → NaN32 (f x y).1) ∧ NaN32 (f x y).2) ∧
  -- `x = ±∞`
  (∀ x y : Binary32, Inf32 x →
    (f x y).1 = (if x = F32.inf32 then ExecFloat.Binary.ofNatBits 0x3f800000
      else ExecFloat.Binary.ofNatBits 0xbf800000) ∧
    (F32.Fin32 y → F32.val y ≠ 0 → (f x y).2 = zeroOf32 (Real.sin (2 * F32.val y))) ∧
    (¬ F32.Fin32 y → (f x y).2 = F32.zero32)) ∧
  -- `x` NaN
  (∀ x y : Binary32, NaN32 x →
    NaN32 (f x y).1 ∧ (¬ (F32.Fin32 y ∧ F32.val y = 0) → NaN32 (f x y).2))

/-- The promise of `ctanhf` at `2^p` ulp. -/
def Spec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (Complex.tanh (c32 (x, y))) p) ∧
  Ends32 f

theorem Spec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ} (h : Spec32 f m)
    (hmn : m ≤ n) : Spec32 f n := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩

/-- `ctanh` on zeros, infinities and NaN. -/
def Ends64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.val x = 0 → (f x y).1 = x) ∧
  (∀ x y : Binary64, F64.Fin64 y → F64.val y = 0 → (f x y).2 = y) ∧
  -- `y` infinite or NaN
  (∀ x y : Binary64, F64.Fin64 x → ¬ F64.Fin64 y →
    (F64.val x ≠ 0 → NaN64 (f x y).1) ∧ NaN64 (f x y).2) ∧
  -- `x = ±∞`
  (∀ x y : Binary64, Inf64 x →
    (f x y).1 = (if x = F64.inf64 then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else ExecFloat.Binary.ofNatBits 0xbff0000000000000) ∧
    (F64.Fin64 y → F64.val y ≠ 0 → (f x y).2 = zeroOf64 (Real.sin (2 * F64.val y))) ∧
    (¬ F64.Fin64 y → (f x y).2 = F64.zero64)) ∧
  -- `x` NaN
  (∀ x y : Binary64, NaN64 x →
    NaN64 (f x y).1 ∧ (¬ (F64.Fin64 y ∧ F64.val y = 0) → NaN64 (f x y).2))

/-- The promise of `ctanh` at `2^p` ulp. -/
def Spec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (Complex.tanh (c64 (x, y))) p) ∧
  Ends64 f

theorem Spec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ} (h : Spec64 f m)
    (hmn : m ≤ n) : Spec64 f n := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩

end Mathri.Complex.Tanh
