/-
The promises of the complex `n`-th root (`crootnf`, `crootn`): the principal value
`z^(1/n)` (`crootC`), for any integer `n ≠ 0` (C's `int64_t`).

Each part of the result is within `2^p` ulp of the part of the exact value at every finite `z ≠ 0`.
The cut is the negative real axis, where the sign of a zero imaginary part says the side, as for
`csqrt`: the imaginary part has the sign of `y·n`.

No standard defines these functions. The special values follow the real `rootn` (a NaN for `n = 0`,
an infinity for a zero `z` and `n < 0`) and `exp(clog(z)/n)` at the infinities; `n = 1` gives `z` and
`n = 2` those of `csqrt`.
-/
module

public import Mathri.Complex.Sqrt.Spec
public import Mathri.Complex.Rootn.Real
public import Mathri.Complex.Word

@[expose] public section

namespace Mathri.Complex.Rootn

open FloatLib.Floats

/-- The sign of the imaginary part: that of `y·n`. -/
def sn32 (y : Binary32) (n : BitVec 64) : Bool := xor (neg32 y) (decide (n.toInt < 0))

/-- `-y` for `n < 0`, else `y`. -/
def flip32 (y : Binary32) (n : BitVec 64) : Binary32 := if n.toInt < 0 then -y else y

/-- The special values of `crootnf` (`f x y n` on `x + iy` and `n`), in order:
* `n = 1`: `x + iy` itself, whatever it is; `n = 0`: NaN in both parts;
* `z = ±0 ± i0`: `+0 + iy` for `n ≥ 2` and `+∞ - iy` for `n < 0`;
* a finite `x > 0` and `y = ±0`: the imaginary part is `y`, or `-y` for `n < 0`;
* `n = 2`: the special values of `csqrtf`;
* `n ≥ 3`: `+∞ ± i0` at `+∞ + iy`, `+∞ ± i∞` at `-∞ + iy` (`y` finite), with the sign of `y`; `+∞ + iy`
  for `y = ±∞` and an `x` that is not a NaN; `+∞ + i NaN` where one part is infinite and the other a NaN;
* `n = -1` and an infinite part: the zeros of the signs of `x` and `-y`; `n ≤ -2`: `+0` and the zero of the
  sign of `-y` (for a NaN `y`, a zero);
* otherwise a NaN gives NaN in both parts. -/
def CrootnEnds32 (f : Binary32 → Binary32 → BitVec 64 → Binary32 × Binary32) : Prop :=
  (∀ x y, f x y 1 = (x, y)) ∧
  (∀ x y, NaN32 (f x y 0).1 ∧ NaN32 (f x y 0).2) ∧
  (∀ x y n, F32.Fin32 x → F32.val x = 0 → F32.Fin32 y → F32.val y = 0 →
    (2 ≤ n.toInt → f x y n = (F32.zero32, y)) ∧ (n.toInt < 0 → f x y n = (F32.inf32, -y))) ∧
  (∀ x y n, F32.Fin32 x → 0 < F32.val x → F32.Fin32 y → F32.val y = 0 → n.toInt ≠ 0 →
    (f x y n).2 = flip32 y n) ∧
  Sqrt.CsqrtEnds32 (fun x y => f x y 2) ∧
  (∀ n, 3 ≤ n.toInt →
    (∀ y, F32.Fin32 y → f F32.inf32 y n = (F32.inf32, sg32 y F32.zero32) ∧
      f F32.ninf32 y n = (F32.inf32, sg32 y F32.inf32)) ∧
    (∀ x y, ¬ NaN32 x → Inf32 y → f x y n = (F32.inf32, y)) ∧
    (∀ x y, NaN32 x ∧ Inf32 y ∨ Inf32 x ∧ NaN32 y → (f x y n).1 = F32.inf32 ∧ NaN32 (f x y n).2)) ∧
  (∀ x y n, Inf32 x ∨ Inf32 y → n.toInt < 0 →
    (f x y n).1 = (if n.toInt = -1 then sg32 x F32.zero32 else F32.zero32) ∧
    F32.Fin32 (f x y n).2 ∧ F32.val (f x y n).2 = 0 ∧
    (¬ NaN32 y → (f x y n).2 = -sg32 y F32.zero32)) ∧
  (∀ x y n, NaN32 x ∨ NaN32 y → ¬ Inf32 x → ¬ Inf32 y → n ≠ 1 →
    NaN32 (f x y n).1 ∧ NaN32 (f x y n).2)

/-- The promise of `crootnf` at `2^p` ulp. -/
def CrootnSpec32 (f : Binary32 → Binary32 → BitVec 64 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y n, F32.Fin32 x → F32.Fin32 y → ¬ (F32.val x = 0 ∧ F32.val y = 0) → n ≠ 0 →
    CClose32 (f x y n) (sideIm (crootC (c32 (x, y)) n.toInt) (F32.val y) (sn32 y n)) p) ∧
  CrootnEnds32 f

/-! ## binary64 -/

def sn64 (y : Binary64) (n : BitVec 64) : Bool := xor (neg64 y) (decide (n.toInt < 0))

def flip64 (y : Binary64) (n : BitVec 64) : Binary64 := if n.toInt < 0 then -y else y

/-- The special values of `crootn`: as `CrootnEnds32`, with those of `csqrt` for `n = 2` written out:
for a finite `z`, `y = ±0` gives `+0` as the real part for `x ≤ 0` (the imaginary part for `x ≥ 0` is
in the clauses above it); `+∞ + iy` at `y = ±∞` for every `x`; at a finite `y`, `+∞ ± i0` for
`x = +∞` and `+0 ± i∞` for `x = -∞`; at a NaN `y`, `+∞ + i NaN` and `NaN ± i∞`. -/
def CrootnEnds64 (f : Binary64 → Binary64 → BitVec 64 → Binary64 × Binary64) : Prop :=
  (∀ x y, f x y 1 = (x, y)) ∧
  (∀ x y, NaN64 (f x y 0).1 ∧ NaN64 (f x y 0).2) ∧
  (∀ x y n, F64.Fin64 x → F64.val x = 0 → F64.Fin64 y → F64.val y = 0 →
    (2 ≤ n.toInt → f x y n = (F64.zero64, y)) ∧ (n.toInt < 0 → f x y n = (F64.inf64, -y))) ∧
  (∀ x y n, F64.Fin64 x → 0 < F64.val x → F64.Fin64 y → F64.val y = 0 → n.toInt ≠ 0 →
    (f x y n).2 = flip64 y n) ∧
  ((∀ x y, F64.Fin64 x → F64.val x ≤ 0 → F64.Fin64 y → F64.val y = 0 → (f x y 2).1 = F64.zero64) ∧
    (∀ x y, Inf64 y → f x y 2 = (F64.inf64, y)) ∧
    (∀ y, F64.Fin64 y → f F64.inf64 y 2 = (F64.inf64, sg64 y F64.zero64) ∧
      f F64.ninf64 y 2 = (F64.zero64, sg64 y F64.inf64)) ∧
    (∀ y, NaN64 y → (f F64.inf64 y 2).1 = F64.inf64 ∧ NaN64 (f F64.inf64 y 2).2 ∧
      NaN64 (f F64.ninf64 y 2).1 ∧ Inf64 (f F64.ninf64 y 2).2)) ∧
  (∀ n, 3 ≤ n.toInt →
    (∀ y, F64.Fin64 y → f F64.inf64 y n = (F64.inf64, sg64 y F64.zero64) ∧
      f F64.ninf64 y n = (F64.inf64, sg64 y F64.inf64)) ∧
    (∀ x y, ¬ NaN64 x → Inf64 y → f x y n = (F64.inf64, y)) ∧
    (∀ x y, NaN64 x ∧ Inf64 y ∨ Inf64 x ∧ NaN64 y → (f x y n).1 = F64.inf64 ∧ NaN64 (f x y n).2)) ∧
  (∀ x y n, Inf64 x ∨ Inf64 y → n.toInt < 0 →
    (f x y n).1 = (if n.toInt = -1 then sg64 x F64.zero64 else F64.zero64) ∧
    F64.Fin64 (f x y n).2 ∧ F64.val (f x y n).2 = 0 ∧
    (¬ NaN64 y → (f x y n).2 = -sg64 y F64.zero64)) ∧
  (∀ x y n, NaN64 x ∨ NaN64 y → ¬ Inf64 x → ¬ Inf64 y → n ≠ 1 →
    NaN64 (f x y n).1 ∧ NaN64 (f x y n).2)

/-- The promise of `crootn` at `2^p` ulp. -/
def CrootnSpec64 (f : Binary64 → Binary64 → BitVec 64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y n, F64.Fin64 x → F64.Fin64 y → ¬ (F64.val x = 0 ∧ F64.val y = 0) → n ≠ 0 →
    CClose64 (f x y n) (sideIm (crootC (c64 (x, y)) n.toInt) (F64.val y) (sn64 y n)) p) ∧
  CrootnEnds64 f

end Mathri.Complex.Rootn
