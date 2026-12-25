/-
The promises of the complex `sinh` and `cosh` (`csinhf`, `ccoshf`, `csinh`, `ccosh`).

    sinh(x + iy) = sinh x cos y + i cosh x sin y,   cosh(x + iy) = cosh x cos y + i sinh x sin y

Each part of the result is within `2^p` ulp of the part of the exact value at every finite argument
(`CClose32`, `CClose64`). The special values are those of ISO C23, G.6.2.4 and G.6.2.5, with the signs
that `conj` and the parity of the functions give the other quadrants. Where Annex G leaves the sign
of a zero or an infinity open, `csinh` gives the sign of `x`, and `ccosh` `+∞`.
-/
module

public import Mathri.Complex.Basic
public import Mathri.Complex.Sinh.Special

@[expose] public section

namespace Mathri.Complex.Sinh

open FloatLib.Floats Mathri.Complex

/-- The zero with the sign of the product of `x` and `y`. -/
def zprod32 (x y : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    ((ExecFloat.Binary.toNatBits x / 2 ^ 31 + ExecFloat.Binary.toNatBits y / 2 ^ 31) % 2 * 2 ^ 31)

/-- As `zprod32`, binary64. -/
def zprod64 (x y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((ExecFloat.Binary.toNatBits x / 2 ^ 63 + ExecFloat.Binary.toNatBits y / 2 ^ 63) % 2 * 2 ^ 63)

/-- A zero, of either sign. -/
def Zero32 (x : Binary32) : Prop := F32.Fin32 x ∧ F32.val x = 0
def Zero64 (x : Binary64) : Prop := F64.Fin64 x ∧ F64.val x = 0

/-- The special values of `csinhf` (`f x y` on `x + iy`), in order:
* `y = ±0`: the imaginary part is `y`, and the real part of `±0`, `±∞` and NaN is `x`;
* `±∞ + iy`, `y ≠ 0` finite: `±∞·cis y`;
* `y` infinite or NaN: a NaN imaginary part; the real part is `x` for `±0` and `±∞`, else a NaN;
* `x` a NaN, `y ≠ 0`: both NaN. -/
def CsinhEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, Zero32 y → (f x y).2 = y ∧ (Zero32 x ∨ Inf32 x → (f x y).1 = x) ∧
    (NaN32 x → NaN32 (f x y).1)) ∧
  (∀ y, F32.Fin32 y → F32.val y ≠ 0 →
    f F32.inf32 y = (infOf32 (Real.cos (F32.val y)), infOf32 (Real.sin (F32.val y))) ∧
    f F32.ninf32 y = (infOf32 (-Real.cos (F32.val y)), infOf32 (Real.sin (F32.val y)))) ∧
  (∀ x y, ¬ F32.Fin32 y → NaN32 (f x y).2 ∧ (Zero32 x ∨ Inf32 x → (f x y).1 = x) ∧
    (F32.Fin32 x → F32.val x ≠ 0 → NaN32 (f x y).1)) ∧
  (∀ x y, NaN32 x → ¬ Zero32 y → NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- As `CsinhEnds32`, binary64. -/
def CsinhEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, Zero64 y → (f x y).2 = y ∧ (Zero64 x ∨ Inf64 x → (f x y).1 = x) ∧
    (NaN64 x → NaN64 (f x y).1)) ∧
  (∀ y, F64.Fin64 y → F64.val y ≠ 0 →
    f F64.inf64 y = (F64.infOf64 (Real.cos (F64.val y)), F64.infOf64 (Real.sin (F64.val y))) ∧
    f F64.ninf64 y = (F64.infOf64 (-Real.cos (F64.val y)), F64.infOf64 (Real.sin (F64.val y)))) ∧
  (∀ x y, ¬ F64.Fin64 y → NaN64 (f x y).2 ∧ (Zero64 x ∨ Inf64 x → (f x y).1 = x) ∧
    (F64.Fin64 x → F64.val x ≠ 0 → NaN64 (f x y).1)) ∧
  (∀ x y, NaN64 x → ¬ Zero64 y → NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The special values of `ccoshf` (`f x y` on `x + iy`), in order:
* `±0 ± i0`: `1` and the zero of sign `x·y`; `±∞ ± i0`: `+∞` and that zero; NaN `± i0`: a NaN and a
  zero;
* `±∞ + iy`, `y ≠ 0` finite: `+∞·cis(±y)`;
* `y` infinite or NaN: at `x = ±0`, a NaN and `x`; at `x = ±∞`, `+∞` and a NaN; else two NaNs;
* `x` a NaN, `y ≠ 0`: both NaN. -/
def CcoshEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, Zero32 y →
    (Zero32 x → F32.Fin32 (f x y).1 ∧ F32.val (f x y).1 = 1 ∧ (f x y).2 = zprod32 x y) ∧
    (Inf32 x → f x y = (F32.inf32, zprod32 x y)) ∧
    (NaN32 x → NaN32 (f x y).1 ∧ Zero32 (f x y).2)) ∧
  (∀ y, F32.Fin32 y → F32.val y ≠ 0 →
    f F32.inf32 y = (infOf32 (Real.cos (F32.val y)), infOf32 (Real.sin (F32.val y))) ∧
    f F32.ninf32 y = (infOf32 (Real.cos (F32.val y)), infOf32 (-Real.sin (F32.val y)))) ∧
  (∀ x y, ¬ F32.Fin32 y →
    (Zero32 x → NaN32 (f x y).1 ∧ (f x y).2 = x) ∧
    (Inf32 x → (f x y).1 = F32.inf32 ∧ NaN32 (f x y).2) ∧
    (F32.Fin32 x → F32.val x ≠ 0 → NaN32 (f x y).1 ∧ NaN32 (f x y).2)) ∧
  (∀ x y, NaN32 x → ¬ Zero32 y → NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- As `CcoshEnds32`, binary64. -/
def CcoshEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, Zero64 y →
    (Zero64 x → F64.Fin64 (f x y).1 ∧ F64.val (f x y).1 = 1 ∧ (f x y).2 = zprod64 x y) ∧
    (Inf64 x → f x y = (F64.inf64, zprod64 x y)) ∧
    (NaN64 x → NaN64 (f x y).1 ∧ Zero64 (f x y).2)) ∧
  (∀ y, F64.Fin64 y → F64.val y ≠ 0 →
    f F64.inf64 y = (F64.infOf64 (Real.cos (F64.val y)), F64.infOf64 (Real.sin (F64.val y))) ∧
    f F64.ninf64 y = (F64.infOf64 (Real.cos (F64.val y)), F64.infOf64 (-Real.sin (F64.val y)))) ∧
  (∀ x y, ¬ F64.Fin64 y →
    (Zero64 x → NaN64 (f x y).1 ∧ (f x y).2 = x) ∧
    (Inf64 x → (f x y).1 = F64.inf64 ∧ NaN64 (f x y).2) ∧
    (F64.Fin64 x → F64.val x ≠ 0 → NaN64 (f x y).1 ∧ NaN64 (f x y).2)) ∧
  (∀ x y, NaN64 x → ¬ Zero64 y → NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The promise of `csinhf` at `2^p` ulp. -/
def CsinhSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → CClose32 (f x y) (Complex.sinh (c32 (x, y))) p) ∧
  CsinhEnds32 f

/-- The promise of `ccoshf` at `2^p` ulp. -/
def CcoshSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → CClose32 (f x y) (Complex.cosh (c32 (x, y))) p) ∧
  CcoshEnds32 f

/-- The promise of `csinh` at `2^p` ulp. -/
def CsinhSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → CClose64 (f x y) (Complex.sinh (c64 (x, y))) p) ∧
  CsinhEnds64 f

/-- The promise of `ccosh` at `2^p` ulp. -/
def CcoshSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → CClose64 (f x y) (Complex.cosh (c64 (x, y))) p) ∧
  CcoshEnds64 f

end Mathri.Complex.Sinh
