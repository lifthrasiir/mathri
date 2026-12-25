/-
The promises of the complex exponentials of base 2 and 10 (`cexp2f`, `cexp10f`, `cexp2`, `cexp10`;
reserved names of ISO C23, 7.33.1).

    B^(x + iy) = B^x cos(y·log B) + i B^x sin(y·log B)

is Mathlib's principal power `(B : ℂ)^z`. Each part of the result is within `2^p` ulp of the part of
the exact value at every finite argument (`CClose32`, `CClose64`). No standard states the special
values: they are those of `cexp` (ISO C23, G.6.3.1) at `z·log B`, stated as in
`Mathri.Complex.Exp.Spec`.
-/
module

public import Mathri.Complex.Basic
public import Mathri.Complex.Word
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace Mathri.Complex.Exp2

open FloatLib.Floats Mathri.Complex

/-- The special values of a complex `B^z`, `L = log B` (`f x y` on `x + iy`), in order:
* `±0 ± i0`: the real part is 1;
* `y = ±0`: the imaginary part is `y`, for every `x`, infinities and NaN included;
* `y` finite: the real parts at `+∞ + iy` and `-∞ + iy` are `∞` and `0` with the sign of
  `cos(y·L)`;
* `y ≠ 0` finite: the imaginary parts there are `∞` and `0` with the sign of `sin(y·L)`;
* `y` infinite or NaN: both parts are NaN at a finite `x`; `+∞ + i NaN` at `x = +∞`; `+0 + i0` at
  `x = -∞`;
* `x` a NaN: the real part is a NaN, and so is the imaginary part unless `y = ±0`. -/
def CexpBEnds32 (L : ℝ) (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, F32.Fin32 x → F32.val x = 0 → F32.Fin32 y → F32.val y = 0 →
    F32.Fin32 (f x y).1 ∧ F32.val (f x y).1 = 1) ∧
  (∀ x y, F32.Fin32 y → F32.val y = 0 → (f x y).2 = y) ∧
  (∀ y, F32.Fin32 y → (f F32.inf32 y).1 = infOf32 (Real.cos (F32.val y * L)) ∧
    (f F32.ninf32 y).1 = zeroOf32 (Real.cos (F32.val y * L))) ∧
  (∀ y, F32.Fin32 y → F32.val y ≠ 0 → (f F32.inf32 y).2 = infOf32 (Real.sin (F32.val y * L)) ∧
    (f F32.ninf32 y).2 = zeroOf32 (Real.sin (F32.val y * L))) ∧
  (∀ y, ¬ F32.Fin32 y → (∀ x, F32.Fin32 x → NaN32 (f x y).1 ∧ NaN32 (f x y).2) ∧
    (f F32.inf32 y).1 = F32.inf32 ∧ NaN32 (f F32.inf32 y).2 ∧
    f F32.ninf32 y = (F32.zero32, F32.zero32)) ∧
  (∀ x y, NaN32 x → NaN32 (f x y).1 ∧ (¬ (F32.Fin32 y ∧ F32.val y = 0) → NaN32 (f x y).2))

/-- The promise of a binary32 complex `B^z` at `2^p` ulp. -/
def CexpBSpec32 (B : ℝ) (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → CClose32 (f x y) ((B : ℂ) ^ c32 (x, y)) p) ∧
  CexpBEnds32 (Real.log B) f

/-- As `CexpBEnds32`, binary64. -/
def CexpBEnds64 (L : ℝ) (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, F64.Fin64 x → F64.val x = 0 → F64.Fin64 y → F64.val y = 0 →
    F64.Fin64 (f x y).1 ∧ F64.val (f x y).1 = 1) ∧
  (∀ x y, F64.Fin64 y → F64.val y = 0 → (f x y).2 = y) ∧
  (∀ y, F64.Fin64 y → (f F64.inf64 y).1 = F64.infOf64 (Real.cos (F64.val y * L)) ∧
    (f F64.ninf64 y).1 = zeroOf64 (Real.cos (F64.val y * L))) ∧
  (∀ y, F64.Fin64 y → F64.val y ≠ 0 → (f F64.inf64 y).2 = F64.infOf64 (Real.sin (F64.val y * L)) ∧
    (f F64.ninf64 y).2 = zeroOf64 (Real.sin (F64.val y * L))) ∧
  (∀ y, ¬ F64.Fin64 y → (∀ x, F64.Fin64 x → NaN64 (f x y).1 ∧ NaN64 (f x y).2) ∧
    (f F64.inf64 y).1 = F64.inf64 ∧ NaN64 (f F64.inf64 y).2 ∧
    f F64.ninf64 y = (F64.zero64, F64.zero64)) ∧
  (∀ x y, NaN64 x → NaN64 (f x y).1 ∧ (¬ (F64.Fin64 y ∧ F64.val y = 0) → NaN64 (f x y).2))

/-- The promise of a binary64 complex `B^z` at `2^p` ulp. -/
def CexpBSpec64 (B : ℝ) (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → CClose64 (f x y) ((B : ℂ) ^ c64 (x, y)) p) ∧
  CexpBEnds64 (Real.log B) f

end Mathri.Complex.Exp2
