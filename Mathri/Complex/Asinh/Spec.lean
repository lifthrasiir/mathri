/-
The promises of the complex inverse hyperbolic sine and cosine (`casinhf`, `cacoshf`, `casinh`, `cacosh`): the principal
values (`casinhC`, `cacoshC`).

Each part of the result is within `2^p` ulp of the part of the exact value at every finite argument.
The cuts of `arsinh` are the imaginary axis beyond `±i`, where the sign of a zero real part says the
side: `arsinh(±0 + 2i) = ±arcosh 2 + iπ/2`. The cut of `arcosh` is the real axis below 1, where the
sign of a zero imaginary part does. The special values are those of ISO C23, G.6.3.1 and G.6.3.2.
-/
module

public import Mathri.Complex.Asin.Spec

@[expose] public section

namespace Mathri.Complex.Asinh

open FloatLib.Floats Mathri.Complex.Asin

/-- The special values of `casinhf` are those of `casinf` with the parts of the argument and of the
result exchanged, since `arsinh z = i arcsin(-iz)`. `f x y` on `x + iy`, in order:
* `y = ±0`: the imaginary part is `y`, for a NaN `x` too, with the real part a NaN;
* `x = ±0`, `|y| ≤ 1`: the real part is `x`;
* `y = ±∞`: `±∞ ± iπ/2` for a finite `x` and `±∞ ± iπ/4` for an infinite one, with the signs of `x`
  and `y`;
* `x = ±∞`, `y` finite: `x`, and `±0` with the sign of `y`;
* an infinite part and a NaN: `±∞ + i NaN`, the sign unspecified for a NaN `x`;
* otherwise a NaN gives NaN in both parts. -/
def CasinhEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  CasinEnds32 (angles false) (fun y x => ((f x y).2, (f x y).1))

/-- The special values of `cacoshf`, in order:
* `y = ±0`: the real part is `+0` for `|x| ≤ 1`, and the imaginary part `y` for `x ≥ 1`;
* an infinite part: the real part is `+∞`, and the imaginary part, with the sign of `y`, `0` at
  `x = +∞` and `π` at `x = -∞` for a finite `y`, `π/4` and `3π/4` there for an infinite one, `π/2`
  for a finite `x`, and NaN where the other part is a NaN;
* `x = ±0` and a NaN `y`: `NaN ± iπ/2`, the sign unspecified;
* otherwise a NaN gives NaN in both parts. -/
def CacoshEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  let A := angles false
  (∀ x y, F32.Fin32 x → F32.Fin32 y → F32.val y = 0 →
    (|F32.val x| ≤ 1 → (f x y).1 = F32.zero32) ∧ (1 ≤ F32.val x → (f x y).2 = y)) ∧
  (∀ x y, Inf32 x ∨ Inf32 y → (f x y).1 = F32.inf32) ∧
  (∀ y, F32.Fin32 y → (f F32.inf32 y).2 = sg32 y F32.zero32 ∧
    (f F32.ninf32 y).2 = sg32 y (ang A.a4)) ∧
  (∀ y, Inf32 y → (f F32.inf32 y).2 = sg32 y (ang A.a1) ∧
    (f F32.ninf32 y).2 = sg32 y (ang A.a3)) ∧
  (∀ x y, F32.Fin32 x → Inf32 y → (f x y).2 = sg32 y (ang A.a2)) ∧
  (∀ x y, Inf32 x ∧ NaN32 y ∨ NaN32 x ∧ Inf32 y → NaN32 (f x y).2) ∧
  (∀ x y, F32.Fin32 x → F32.val x = 0 → NaN32 y →
    NaN32 (f x y).1 ∧ (f x y).2 = sg32 y (ang A.a2)) ∧
  (∀ x y, ¬ Inf32 x → ¬ Inf32 y → ¬ (F32.Fin32 x ∧ F32.val x = 0) → NaN32 x ∨ NaN32 y →
    NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- The promise of `casinhf` at `2^p` ulp. -/
def CasinhSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (sideRe (casinhC (c32 (x, y))) (F32.val x) (neg32 x)) p) ∧
  CasinhEnds32 f

/-- The promise of `cacoshf` at `2^p` ulp. -/
def CacoshSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (sideIm (cacoshC (c32 (x, y))) (F32.val y) (neg32 y)) p) ∧
  CacoshEnds32 f

/-! ## binary64 -/

/-- The special values of `casinh` are those of `casin` with the parts of the argument and of the
result exchanged, since `arsinh z = i arcsin(-iz)`. `f x y` on `x + iy`, in order:
* `y = ±0`: the imaginary part is `y`, for a NaN `x` too, with the real part a NaN;
* `x = ±0`, `|y| ≤ 1`: the real part is `x`;
* `y = ±∞`: `±∞ ± iπ/2` for a finite `x` and `±∞ ± iπ/4` for an infinite one, with the signs of `x`
  and `y`;
* `x = ±∞`, `y` finite: `x`, and `±0` with the sign of `y`;
* an infinite part and a NaN: `±∞ + i NaN`, the sign unspecified for a NaN `x`;
* otherwise a NaN gives NaN in both parts. -/
def CasinhEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  CasinEnds64 (angles64 false) (fun y x => ((f x y).2, (f x y).1))

/-- The special values of `cacosh`, in order:
* `y = ±0`: the real part is `+0` for `|x| ≤ 1`, and the imaginary part `y` for `x ≥ 1`;
* an infinite part: the real part is `+∞`, and the imaginary part, with the sign of `y`, `0` at
  `x = +∞` and `π` at `x = -∞` for a finite `y`, `π/4` and `3π/4` there for an infinite one, `π/2`
  for a finite `x`, and NaN where the other part is a NaN;
* `x = ±0` and a NaN `y`: `NaN ± iπ/2`, the sign unspecified;
* otherwise a NaN gives NaN in both parts. -/
def CacoshEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  let A := angles64 false
  (∀ x y, F64.Fin64 x → F64.Fin64 y → F64.val y = 0 →
    (|F64.val x| ≤ 1 → (f x y).1 = F64.zero64) ∧ (1 ≤ F64.val x → (f x y).2 = y)) ∧
  (∀ x y, Inf64 x ∨ Inf64 y → (f x y).1 = F64.inf64) ∧
  (∀ y, F64.Fin64 y → (f F64.inf64 y).2 = sg64 y F64.zero64 ∧
    (f F64.ninf64 y).2 = sg64 y (ang64 A.a4)) ∧
  (∀ y, Inf64 y → (f F64.inf64 y).2 = sg64 y (ang64 A.a1) ∧
    (f F64.ninf64 y).2 = sg64 y (ang64 A.a3)) ∧
  (∀ x y, F64.Fin64 x → Inf64 y → (f x y).2 = sg64 y (ang64 A.a2)) ∧
  (∀ x y, Inf64 x ∧ NaN64 y ∨ NaN64 x ∧ Inf64 y → NaN64 (f x y).2) ∧
  (∀ x y, F64.Fin64 x → F64.val x = 0 → NaN64 y →
    NaN64 (f x y).1 ∧ (f x y).2 = sg64 y (ang64 A.a2)) ∧
  (∀ x y, ¬ Inf64 x → ¬ Inf64 y → ¬ (F64.Fin64 x ∧ F64.val x = 0) → NaN64 x ∨ NaN64 y →
    NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The promise of `casinh` at `2^p` ulp. -/
def CasinhSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (sideRe (casinhC (c64 (x, y))) (F64.val x) (neg64 x)) p) ∧
  CasinhEnds64 f

/-- The promise of `cacosh` at `2^p` ulp. -/
def CacoshSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (sideIm (cacoshC (c64 (x, y))) (F64.val y) (neg64 y)) p) ∧
  CacoshEnds64 f

end Mathri.Complex.Asinh
