/-
The promises of the complex square root (`csqrtf`, `csqrt`): the principal value `√z`
(`csqrtC`), whose real part is not negative.

Each part of the result is within `2^p` ulp of the part of the exact value at every finite argument.
The cut is the negative real axis, where the sign of a zero imaginary part says the side: `√(-4 + i0)`
is `2i` and `√(-4 - i0)` is `-2i`. The special values are those of ISO C23, G.6.4.2, with the signs
that `conj` gives the lower half-plane.
-/
module

public import Mathri.Complex.Sqrt.Sign

@[expose] public section

namespace Mathri.Complex.Sqrt

open FloatLib.Floats

/-- The special values of `csqrtf` (`f x y` on `x + iy`), in order:
* `y = ±0`: the imaginary part is `y` for `x ≥ 0`, and the real part `+0` for `x ≤ 0`, `±0` included;
* `y = ±∞`: `+∞ + iy` for every `x`, NaN included;
* `y` finite: `+∞ ± i0` at `x = +∞` and `+0 ± i∞` at `x = -∞`, with the sign of `y`;
* `y` a NaN: `+∞ + i NaN` at `x = +∞` and `NaN ± i∞` at `x = -∞`, the sign unspecified;
* otherwise a NaN gives NaN in both parts. -/
def CsqrtEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → F32.val y = 0 →
    (0 ≤ F32.val x → (f x y).2 = y) ∧ (F32.val x ≤ 0 → (f x y).1 = F32.zero32)) ∧
  (∀ x y, Inf32 y → f x y = (F32.inf32, y)) ∧
  (∀ y, F32.Fin32 y → f F32.inf32 y = (F32.inf32, sg32 y F32.zero32) ∧
    f F32.ninf32 y = (F32.zero32, sg32 y F32.inf32)) ∧
  (∀ y, NaN32 y → (f F32.inf32 y).1 = F32.inf32 ∧ NaN32 (f F32.inf32 y).2 ∧
    NaN32 (f F32.ninf32 y).1 ∧ Inf32 (f F32.ninf32 y).2) ∧
  (∀ x y, ¬ Inf32 x → ¬ Inf32 y → NaN32 x ∨ NaN32 y → NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- The promise of `csqrtf` at `2^p` ulp. -/
def CsqrtSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (sideIm (csqrtC (c32 (x, y))) (F32.val y) (neg32 y)) p) ∧
  CsqrtEnds32 f

/-- The special values of `csqrt`, as those of `csqrtf` (`CsqrtEnds32`). -/
def CsqrtEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → F64.val y = 0 →
    (0 ≤ F64.val x → (f x y).2 = y) ∧ (F64.val x ≤ 0 → (f x y).1 = F64.zero64)) ∧
  (∀ x y, Inf64 y → f x y = (F64.inf64, y)) ∧
  (∀ y, F64.Fin64 y → f F64.inf64 y = (F64.inf64, sg64 y F64.zero64) ∧
    f F64.ninf64 y = (F64.zero64, sg64 y F64.inf64)) ∧
  (∀ y, NaN64 y → (f F64.inf64 y).1 = F64.inf64 ∧ NaN64 (f F64.inf64 y).2 ∧
    NaN64 (f F64.ninf64 y).1 ∧ Inf64 (f F64.ninf64 y).2) ∧
  (∀ x y, ¬ Inf64 x → ¬ Inf64 y → NaN64 x ∨ NaN64 y → NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The promise of `csqrt` at `2^p` ulp. -/
def CsqrtSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (sideIm (csqrtC (c64 (x, y))) (F64.val y) (neg64 y)) p) ∧
  CsqrtEnds64 f

end Mathri.Complex.Sqrt
