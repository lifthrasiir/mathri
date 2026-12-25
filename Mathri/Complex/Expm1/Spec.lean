/-
What a complex `B^z - 1` promises: each part within `e` ulp of the modulus `‖B^z - 1‖`
(`Mathri.Complex.NClose64`), and the special values, which are those of `cexp` (ISO C23, G.6.3.1)
minus 1. The values are those of `E`: `Complex.exp`, or `(B : ℂ) ^ ·`, whose angle at `x + iy` is
`y·L`, `L = log B`.
-/
module

public import Mathri.Complex.Norm
public import Mathri.Complex.Word

@[expose] public section

namespace Mathri.Complex.Expm1

open FloatLib.Floats Mathri.Complex

/-- `-1` in binary32. -/
def mone32 : Binary32 := ExecFloat.Binary.ofNatBits 0xbf800000

/-- `-1` in binary64. -/
def mone64 : Binary64 := ExecFloat.Binary.ofNatBits 0xbff0000000000000

/-- The special values of a complex `B^z - 1`, `L = log B` (`f x y` on `x + iy`), in order:
* `±0 ± i0`: itself;
* `y = ±0`: the imaginary part is `y`, for every `x`, infinities and NaN included; the real part is
  `+∞` at `x = +∞` and `-1` at `x = -∞`;
* `y ≠ 0` finite: at `+∞ + iy` the parts are infinities with the signs of `cos(y·L)` and `sin(y·L)`;
  at `-∞ + iy` they are `-1` and a zero with the sign of `sin(y·L)`;
* `y` infinite or NaN: both parts are NaN at a finite `x`; `+∞ + i NaN` at `x = +∞`; `-1 + i0` at
  `x = -∞`;
* `x` a NaN: the real part is a NaN, and so is the imaginary part unless `y = ±0`. -/
def Cm1Ends32 (L : ℝ) (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, F32.Fin32 x → F32.val x = 0 → F32.Fin32 y → F32.val y = 0 → f x y = (x, y)) ∧
  (∀ y, F32.Fin32 y → F32.val y = 0 → (∀ x, (f x y).2 = y) ∧ (f F32.inf32 y).1 = F32.inf32 ∧
    (f F32.ninf32 y).1 = mone32) ∧
  (∀ y, F32.Fin32 y → F32.val y ≠ 0 →
    f F32.inf32 y = (infOf32 (Real.cos (F32.val y * L)), infOf32 (Real.sin (F32.val y * L))) ∧
    f F32.ninf32 y = (mone32, zeroOf32 (Real.sin (F32.val y * L)))) ∧
  (∀ y, ¬ F32.Fin32 y → (∀ x, F32.Fin32 x → NaN32 (f x y).1 ∧ NaN32 (f x y).2) ∧
    (f F32.inf32 y).1 = F32.inf32 ∧ NaN32 (f F32.inf32 y).2 ∧ f F32.ninf32 y = (mone32, F32.zero32)) ∧
  (∀ x y, NaN32 x → NaN32 (f x y).1 ∧ (¬ (F32.Fin32 y ∧ F32.val y = 0) → NaN32 (f x y).2))

/-- The promise of a binary32 complex `E(z) - 1` at `e` ulp of the modulus. -/
def Cm1Spec32 (E : ℂ → ℂ) (L : ℝ) (f : Binary32 → Binary32 → Binary32 × Binary32) (e : ℝ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → NClose32 (f x y) (E (c32 (x, y)) - 1) e) ∧ Cm1Ends32 L f

/-- As `Cm1Ends32`, binary64. -/
def Cm1Ends64 (L : ℝ) (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, F64.Fin64 x → F64.val x = 0 → F64.Fin64 y → F64.val y = 0 → f x y = (x, y)) ∧
  (∀ y, F64.Fin64 y → F64.val y = 0 → (∀ x, (f x y).2 = y) ∧ (f F64.inf64 y).1 = F64.inf64 ∧
    (f F64.ninf64 y).1 = mone64) ∧
  (∀ y, F64.Fin64 y → F64.val y ≠ 0 →
    f F64.inf64 y =
      (F64.infOf64 (Real.cos (F64.val y * L)), F64.infOf64 (Real.sin (F64.val y * L))) ∧
    f F64.ninf64 y = (mone64, zeroOf64 (Real.sin (F64.val y * L)))) ∧
  (∀ y, ¬ F64.Fin64 y → (∀ x, F64.Fin64 x → NaN64 (f x y).1 ∧ NaN64 (f x y).2) ∧
    (f F64.inf64 y).1 = F64.inf64 ∧ NaN64 (f F64.inf64 y).2 ∧ f F64.ninf64 y = (mone64, F64.zero64)) ∧
  (∀ x y, NaN64 x → NaN64 (f x y).1 ∧ (¬ (F64.Fin64 y ∧ F64.val y = 0) → NaN64 (f x y).2))

/-- The promise of a binary64 complex `E(z) - 1` at `e` ulp of the modulus. -/
def Cm1Spec64 (E : ℂ → ℂ) (L : ℝ) (f : Binary64 → Binary64 → Binary64 × Binary64) (e : ℝ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → NClose64 (f x y) (E (c64 (x, y)) - 1) e) ∧ Cm1Ends64 L f

theorem Cm1Spec32.mono {E : ℂ → ℂ} {L : ℝ} {f : Binary32 → Binary32 → Binary32 × Binary32}
    {a b : ℝ} (h : Cm1Spec32 E L f a) (hab : a ≤ b) : Cm1Spec32 E L f b :=
  ⟨fun x y hx hy => (h.1 x y hx hy).mono hab, h.2⟩

theorem Cm1Spec64.mono {E : ℂ → ℂ} {L : ℝ} {f : Binary64 → Binary64 → Binary64 × Binary64}
    {a b : ℝ} (h : Cm1Spec64 E L f a) (hab : a ≤ b) : Cm1Spec64 E L f b :=
  ⟨fun x y hx hy => (h.1 x y hx hy).mono hab, h.2⟩

end Mathri.Complex.Expm1
