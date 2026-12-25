/-
The promises of the complex `sinpi` and `cospi` (`csinpif`, `ccospif`, `csinpi`, `ccospi`):
`csinpi(z) = sin(πz)` and `ccospi(z) = cos(πz)`, each part within `2^p` ulp of the part of the exact
value at every finite argument.

No standard gives their special values. They are those of `csin` and `ccos` (ISO C23, G.6, through
`-i csinh(iz)` and `ccosh(iz)`; `Mathri.Complex.Sin.Spec`) with `sin πx` and `cos πx` for the factors, and
the zeros of these factors are exact, as in the real functions (IEEE 754-2019, 9.2; `Mathri.Pi.Spec`):

    sin(π(x + iy)) = b + ia  where a + ib = sinh(π(y + ix)),    cos(π(x + iy)) = cosh(π(-y + ix)).

A part whose factor is an exact zero is a zero on the whole line, infinite and NaN `y` included, as
the imaginary part of `csinh(z)` is on the real axis.
-/
module

public import Mathri.Complex.Sinh.Spec
public import Mathri.Pi.Spec

@[expose] public section

namespace Mathri.Complex.Pi

open FloatLib.Floats Mathri.Complex
open Mathri.Complex.Sinh (Zero32 Zero64)

/-- An infinity times `r`: the infinity of the sign of `r`, or a zero for `r = 0`. -/
def InfPart32 (w : Binary32) (r : ℝ) : Prop := (r ≠ 0 → w = infOf32 r) ∧ (r = 0 → Zero32 w)
def InfPart64 (w : Binary64) (r : ℝ) : Prop := (r ≠ 0 → w = F64.infOf64 r) ∧ (r = 0 → Zero64 w)

/-- A part at a NaN: a zero where its factor is an exact zero (`z`), else a NaN. -/
def NaNPart32 (w : Binary32) (z : Prop) : Prop := (z → Zero32 w) ∧ (¬ z → NaN32 w)
def NaNPart64 (w : Binary64) (z : Prop) : Prop := (z → Zero64 w) ∧ (¬ z → NaN64 w)

/-- The special values of `sinh(π(u + iv))` (`f u v`), in order:
* `v = ±0`, `v` infinite or NaN: as `csinhf` (`Mathri.Complex.Sinh.CsinhEnds32`);
* `±∞ + iv`, `v ≠ 0` finite: `±∞·cis(πv)`, a part whose `cos` or `sin` is 0 being a zero;
* `u` a NaN: NaN, but a zero for a part whose `cos` or `sin` is 0, as at `v = ±0`;
* finite `u`, `v`: a zero real part where `cos πv = 0`, and at an integer `v` the zero of the sign
  of `v` as the imaginary part. -/
def CsinhpiEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ u v, Zero32 v → (f u v).2 = v ∧ (Zero32 u ∨ Inf32 u → (f u v).1 = u) ∧
    (NaN32 u → NaN32 (f u v).1)) ∧
  (∀ v, F32.Fin32 v → F32.val v ≠ 0 →
    InfPart32 (f F32.inf32 v).1 (Real.cos (Real.pi * F32.val v)) ∧
    InfPart32 (f F32.inf32 v).2 (Real.sin (Real.pi * F32.val v)) ∧
    InfPart32 (f F32.ninf32 v).1 (-Real.cos (Real.pi * F32.val v)) ∧
    InfPart32 (f F32.ninf32 v).2 (Real.sin (Real.pi * F32.val v))) ∧
  (∀ u v, ¬ F32.Fin32 v → NaN32 (f u v).2 ∧ (Zero32 u ∨ Inf32 u → (f u v).1 = u) ∧
    (F32.Fin32 u → F32.val u ≠ 0 → NaN32 (f u v).1)) ∧
  (∀ u v, NaN32 u → ¬ Zero32 v → NaNPart32 (f u v).1 (F32.Fin32 v ∧ Real.cos (Real.pi * F32.val v) = 0) ∧
    NaNPart32 (f u v).2 (F32.Fin32 v ∧ Real.sin (Real.pi * F32.val v) = 0)) ∧
  (∀ u v, F32.Fin32 u → F32.Fin32 v →
    (∀ n : ℤ, F32.val v = n + 1 / 2 → Zero32 (f u v).1) ∧
    (∀ n : ℤ, F32.val v = n →
      (f u v).2 = ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf32 v)))

/-- The special values of `cosh(π(u + iv))`, as `CsinhpiEnds32`; the imaginary part is a zero at an
integer `v`. -/
def CcoshpiEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ u v, Zero32 v →
    (Zero32 u → F32.Fin32 (f u v).1 ∧ F32.val (f u v).1 = 1 ∧ (f u v).2 = Sinh.zprod32 u v) ∧
    (Inf32 u → f u v = (F32.inf32, Sinh.zprod32 u v)) ∧
    (NaN32 u → NaN32 (f u v).1 ∧ Zero32 (f u v).2)) ∧
  (∀ v, F32.Fin32 v → F32.val v ≠ 0 →
    InfPart32 (f F32.inf32 v).1 (Real.cos (Real.pi * F32.val v)) ∧
    InfPart32 (f F32.inf32 v).2 (Real.sin (Real.pi * F32.val v)) ∧
    InfPart32 (f F32.ninf32 v).1 (Real.cos (Real.pi * F32.val v)) ∧
    InfPart32 (f F32.ninf32 v).2 (-Real.sin (Real.pi * F32.val v))) ∧
  (∀ u v, ¬ F32.Fin32 v →
    (Zero32 u → NaN32 (f u v).1 ∧ (f u v).2 = u) ∧
    (Inf32 u → (f u v).1 = F32.inf32 ∧ NaN32 (f u v).2) ∧
    (F32.Fin32 u → F32.val u ≠ 0 → NaN32 (f u v).1 ∧ NaN32 (f u v).2)) ∧
  (∀ u v, NaN32 u → ¬ Zero32 v → NaNPart32 (f u v).1 (F32.Fin32 v ∧ Real.cos (Real.pi * F32.val v) = 0) ∧
    NaNPart32 (f u v).2 (F32.Fin32 v ∧ Real.sin (Real.pi * F32.val v) = 0)) ∧
  (∀ u v, F32.Fin32 u → F32.Fin32 v →
    (∀ n : ℤ, F32.val v = n + 1 / 2 → Zero32 (f u v).1) ∧
    (∀ n : ℤ, F32.val v = n → Zero32 (f u v).2))

/-- The special values of `sinh(π(u + iv))` (`f u v`), in order:
* `v = ±0`, `v` infinite or NaN: as `csinh` (`Mathri.Complex.Sinh.CsinhEnds64`);
* `±∞ + iv`, `v ≠ 0` finite: `±∞·cis(πv)`, a part whose `cos` or `sin` is 0 being a zero;
* `u` a NaN: NaN, but a zero for a part whose `cos` or `sin` is 0, as at `v = ±0`;
* finite `u`, `v`: a zero real part where `cos πv = 0`, and at an integer `v` the zero of the sign
  of `v` as the imaginary part. -/
def CsinhpiEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ u v, Zero64 v → (f u v).2 = v ∧ (Zero64 u ∨ Inf64 u → (f u v).1 = u) ∧
    (NaN64 u → NaN64 (f u v).1)) ∧
  (∀ v, F64.Fin64 v → F64.val v ≠ 0 →
    InfPart64 (f F64.inf64 v).1 (Real.cos (Real.pi * F64.val v)) ∧
    InfPart64 (f F64.inf64 v).2 (Real.sin (Real.pi * F64.val v)) ∧
    InfPart64 (f F64.ninf64 v).1 (-Real.cos (Real.pi * F64.val v)) ∧
    InfPart64 (f F64.ninf64 v).2 (Real.sin (Real.pi * F64.val v))) ∧
  (∀ u v, ¬ F64.Fin64 v → NaN64 (f u v).2 ∧ (Zero64 u ∨ Inf64 u → (f u v).1 = u) ∧
    (F64.Fin64 u → F64.val u ≠ 0 → NaN64 (f u v).1)) ∧
  (∀ u v, NaN64 u → ¬ Zero64 v → NaNPart64 (f u v).1 (F64.Fin64 v ∧ Real.cos (Real.pi * F64.val v) = 0) ∧
    NaNPart64 (f u v).2 (F64.Fin64 v ∧ Real.sin (Real.pi * F64.val v) = 0)) ∧
  (∀ u v, F64.Fin64 u → F64.Fin64 v →
    (∀ n : ℤ, F64.val v = n + 1 / 2 → Zero64 (f u v).1) ∧
    (∀ n : ℤ, F64.val v = n →
      (f u v).2 = ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 v)))

/-- The special values of `cosh(π(u + iv))`, as `CsinhpiEnds64`; the imaginary part is a zero at an
integer `v`. -/
def CcoshpiEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ u v, Zero64 v →
    (Zero64 u → F64.Fin64 (f u v).1 ∧ F64.val (f u v).1 = 1 ∧ (f u v).2 = Sinh.zprod64 u v) ∧
    (Inf64 u → f u v = (F64.inf64, Sinh.zprod64 u v)) ∧
    (NaN64 u → NaN64 (f u v).1 ∧ Zero64 (f u v).2)) ∧
  (∀ v, F64.Fin64 v → F64.val v ≠ 0 →
    InfPart64 (f F64.inf64 v).1 (Real.cos (Real.pi * F64.val v)) ∧
    InfPart64 (f F64.inf64 v).2 (Real.sin (Real.pi * F64.val v)) ∧
    InfPart64 (f F64.ninf64 v).1 (Real.cos (Real.pi * F64.val v)) ∧
    InfPart64 (f F64.ninf64 v).2 (-Real.sin (Real.pi * F64.val v))) ∧
  (∀ u v, ¬ F64.Fin64 v →
    (Zero64 u → NaN64 (f u v).1 ∧ (f u v).2 = u) ∧
    (Inf64 u → (f u v).1 = F64.inf64 ∧ NaN64 (f u v).2) ∧
    (F64.Fin64 u → F64.val u ≠ 0 → NaN64 (f u v).1 ∧ NaN64 (f u v).2)) ∧
  (∀ u v, NaN64 u → ¬ Zero64 v → NaNPart64 (f u v).1 (F64.Fin64 v ∧ Real.cos (Real.pi * F64.val v) = 0) ∧
    NaNPart64 (f u v).2 (F64.Fin64 v ∧ Real.sin (Real.pi * F64.val v) = 0)) ∧
  (∀ u v, F64.Fin64 u → F64.Fin64 v →
    (∀ n : ℤ, F64.val v = n + 1 / 2 → Zero64 (f u v).1) ∧
    (∀ n : ℤ, F64.val v = n → Zero64 (f u v).2))

/-- The promise of `csinpif` at `2^p` ulp. -/
def CsinpiSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (Complex.sin (Real.pi * c32 (x, y))) p) ∧
  CsinhpiEnds32 (fun u v => (f v u).swap)

/-- The promise of `ccospif` at `2^p` ulp. -/
def CcospiSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (Complex.cos (Real.pi * c32 (x, y))) p) ∧
  CcoshpiEnds32 (fun u v => f v (-u))

/-- The promise of `csinpi` at `2^p` ulp. -/
def CsinpiSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (Complex.sin (Real.pi * c64 (x, y))) p) ∧
  CsinhpiEnds64 (fun u v => (f v u).swap)

/-- The promise of `ccospi` at `2^p` ulp. -/
def CcospiSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (Complex.cos (Real.pi * c64 (x, y))) p) ∧
  CcoshpiEnds64 (fun u v => f v (-u))

end Mathri.Complex.Pi
