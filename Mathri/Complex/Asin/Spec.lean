/-
The promises of the complex inverse sine and cosine (`casinf`, `cacosf`, `casin`, `cacos`) and of the
same over `π` (`casinpif`, `cacospif`, `casinpi`, `cacospi`; the names are reserved by C23, 7.33.1):
the principal values (`casinC`, `cacosC`) and those divided by `π`.

Each part of the result is within `2^p` ulp of the part of the exact value at every finite argument.
The cuts are the real axis beyond `±1`, where the sign of a zero imaginary part says the side:
`arcsin(2 ± i0) = π/2 ± i arcosh 2` and `arccos(2 ± i0) = 0 ∓ i arcosh 2`. The special values are
those of ISO C23, G.6.2.1 for `cacos`, and G.6.3.2 for `casin(z) = -i casinh(iz)`; those over `π`
have the same with the angles in half-turns.
-/
module

public import Mathri.Complex.Asin.Real
public import Mathri.Complex.Sqrt.Sign

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats

/-- `arcsin(z)/π` and `arccos(z)/π`. -/
noncomputable def casinpiC (z : ℂ) : ℂ := casinC z / (Real.pi : ℂ)
noncomputable def cacospiC (z : ℂ) : ℂ := cacosC z / (Real.pi : ℂ)

/-- The angles that the special values take, as words; for binary32 (`angles`): `π/4`, `π/2`, `3π/4` and `π`, rounded
to nearest, or `1/4`, `1/2`, `3/4` and `1` in half-turns. -/
structure Angles where
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ

def angles (pi : Bool) : Angles :=
  if pi then ⟨0x3e800000, 0x3f000000, 0x3f400000, 0x3f800000⟩
  else ⟨0x3f490fdb, 0x3fc90fdb, 0x4016cbe4, 0x40490fdb⟩

/-- The binary32 with the word `w`. -/
def ang (w : ℕ) : Binary32 := ExecFloat.Binary.ofNatBits w

/-- The special values of `casinf` (`f x y` on `x + iy`), in order:
* `x = ±0`: the real part is `x`, for a NaN `y` too, with the imaginary part a NaN;
* `y = ±0`, `|x| ≤ 1`: the imaginary part is `y`;
* `x = ±∞`: `±π/2` for a finite `y` and `±π/4` for an infinite one, with `±∞` of the sign of `y`;
* `y = ±∞`, `x` finite: `±0` with the sign of `x`, and `y`;
* an infinite part and a NaN: `NaN ± i∞`, the sign unspecified for a NaN `y`;
* otherwise a NaN gives NaN in both parts. -/
def CasinEnds32 (A : Angles) (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, F32.Fin32 x → F32.val x = 0 → (F32.Fin32 y → (f x y).1 = x) ∧
    (NaN32 y → (f x y).1 = x ∧ NaN32 (f x y).2)) ∧
  (∀ x y, F32.Fin32 x → F32.Fin32 y → F32.val y = 0 → |F32.val x| ≤ 1 → (f x y).2 = y) ∧
  (∀ x y, Inf32 x → (F32.Fin32 y → f x y = (sg32 x (ang A.a2), sg32 y F32.inf32)) ∧
    (Inf32 y → f x y = (sg32 x (ang A.a1), sg32 y F32.inf32))) ∧
  (∀ x y, F32.Fin32 x → Inf32 y → f x y = (sg32 x F32.zero32, sg32 y F32.inf32)) ∧
  (∀ x y, Inf32 x ∧ NaN32 y ∨ NaN32 x ∧ Inf32 y →
    NaN32 (f x y).1 ∧ (f x y).2 = sg32 y F32.inf32) ∧
  (∀ x y, ¬ Inf32 x → ¬ Inf32 y → ¬ (F32.Fin32 x ∧ F32.val x = 0) → NaN32 x ∨ NaN32 y →
    NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- The special values of `cacosf`, in order:
* `y = ±0`: the real part is `+0` for `x ≥ 1`, and the imaginary part `-y` for `|x| ≤ 1`;
* an infinite part: the imaginary part is `±∞` with the sign of `-y` (unspecified for a NaN `y`),
  and the real part `+0` at `x = +∞` and `π` at `x = -∞` for a finite `y`, `π/4` and `3π/4` there for
  an infinite one, `π/2` for a finite `x`, and NaN where the other part is a NaN;
* `x = ±0` and a NaN `y`: `π/2 + i NaN`;
* otherwise a NaN gives NaN in both parts. -/
def CacosEnds32 (A : Angles) (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → F32.val y = 0 → (1 ≤ F32.val x → (f x y).1 = F32.zero32) ∧
    (|F32.val x| ≤ 1 → (f x y).2 = -y)) ∧
  (∀ x y, Inf32 x ∨ Inf32 y → (f x y).2 = -sg32 y F32.inf32) ∧
  (∀ y, F32.Fin32 y → (f F32.inf32 y).1 = F32.zero32 ∧ (f F32.ninf32 y).1 = ang A.a4) ∧
  (∀ y, Inf32 y → (f F32.inf32 y).1 = ang A.a1 ∧ (f F32.ninf32 y).1 = ang A.a3) ∧
  (∀ x y, F32.Fin32 x → Inf32 y → (f x y).1 = ang A.a2) ∧
  (∀ x y, Inf32 x ∧ NaN32 y ∨ NaN32 x ∧ Inf32 y → NaN32 (f x y).1) ∧
  (∀ x y, F32.Fin32 x → F32.val x = 0 → NaN32 y → (f x y).1 = ang A.a2 ∧ NaN32 (f x y).2) ∧
  (∀ x y, ¬ Inf32 x → ¬ Inf32 y → ¬ (F32.Fin32 x ∧ F32.val x = 0) → NaN32 x ∨ NaN32 y →
    NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- The promise of `casinf` at `2^p` ulp. -/
def CasinSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (sideIm (casinC (c32 (x, y))) (F32.val y) (neg32 y)) p) ∧
  CasinEnds32 (angles false) f

/-- The promise of `casinpif` at `2^p` ulp. -/
def CasinpiSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (sideIm (casinpiC (c32 (x, y))) (F32.val y) (neg32 y)) p) ∧
  CasinEnds32 (angles true) f

/-- The promise of `cacosf` at `2^p` ulp. -/
def CacosSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (sideIm (cacosC (c32 (x, y))) (F32.val y) (!neg32 y)) p) ∧
  CacosEnds32 (angles false) f

/-- The promise of `cacospif` at `2^p` ulp. -/
def CacospiSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y →
    CClose32 (f x y) (sideIm (cacospiC (c32 (x, y))) (F32.val y) (!neg32 y)) p) ∧
  CacosEnds32 (angles true) f

/-! ## binary64 -/

/-- The angles, as binary64 words. -/
def angles64 (pi : Bool) : Angles :=
  if pi then ⟨0x3fd0000000000000, 0x3fe0000000000000, 0x3fe8000000000000, 0x3ff0000000000000⟩
  else ⟨0x3fe921fb54442d18, 0x3ff921fb54442d18, 0x4002d97c7f3321d2, 0x400921fb54442d18⟩

/-- The binary64 with the word `w`. -/
def ang64 (w : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- The special values of `casin` (`f x y` on `x + iy`), in order:
* `x = ±0`: the real part is `x`, for a NaN `y` too, with the imaginary part a NaN;
* `y = ±0`, `|x| ≤ 1`: the imaginary part is `y`;
* `x = ±∞`: `±π/2` for a finite `y` and `±π/4` for an infinite one, with `±∞` of the sign of `y`;
* `y = ±∞`, `x` finite: `±0` with the sign of `x`, and `y`;
* an infinite part and a NaN: `NaN ± i∞`, the sign unspecified for a NaN `y`;
* otherwise a NaN gives NaN in both parts. -/
def CasinEnds64 (A : Angles) (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, F64.Fin64 x → F64.val x = 0 → (F64.Fin64 y → (f x y).1 = x) ∧
    (NaN64 y → (f x y).1 = x ∧ NaN64 (f x y).2)) ∧
  (∀ x y, F64.Fin64 x → F64.Fin64 y → F64.val y = 0 → |F64.val x| ≤ 1 → (f x y).2 = y) ∧
  (∀ x y, Inf64 x → (F64.Fin64 y → f x y = (sg64 x (ang64 A.a2), sg64 y F64.inf64)) ∧
    (Inf64 y → f x y = (sg64 x (ang64 A.a1), sg64 y F64.inf64))) ∧
  (∀ x y, F64.Fin64 x → Inf64 y → f x y = (sg64 x F64.zero64, sg64 y F64.inf64)) ∧
  (∀ x y, Inf64 x ∧ NaN64 y ∨ NaN64 x ∧ Inf64 y →
    NaN64 (f x y).1 ∧ (f x y).2 = sg64 y F64.inf64) ∧
  (∀ x y, ¬ Inf64 x → ¬ Inf64 y → ¬ (F64.Fin64 x ∧ F64.val x = 0) → NaN64 x ∨ NaN64 y →
    NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The special values of `cacos`, in order:
* `y = ±0`: the real part is `+0` for `x ≥ 1`, and the imaginary part `-y` for `|x| ≤ 1`;
* an infinite part: the imaginary part is `±∞` with the sign of `-y` (unspecified for a NaN `y`),
  and the real part `+0` at `x = +∞` and `π` at `x = -∞` for a finite `y`, `π/4` and `3π/4` there for
  an infinite one, `π/2` for a finite `x`, and NaN where the other part is a NaN;
* `x = ±0` and a NaN `y`: `π/2 + i NaN`;
* otherwise a NaN gives NaN in both parts. -/
def CacosEnds64 (A : Angles) (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → F64.val y = 0 → (1 ≤ F64.val x → (f x y).1 = F64.zero64) ∧
    (|F64.val x| ≤ 1 → (f x y).2 = -y)) ∧
  (∀ x y, Inf64 x ∨ Inf64 y → (f x y).2 = -sg64 y F64.inf64) ∧
  (∀ y, F64.Fin64 y → (f F64.inf64 y).1 = F64.zero64 ∧ (f F64.ninf64 y).1 = ang64 A.a4) ∧
  (∀ y, Inf64 y → (f F64.inf64 y).1 = ang64 A.a1 ∧ (f F64.ninf64 y).1 = ang64 A.a3) ∧
  (∀ x y, F64.Fin64 x → Inf64 y → (f x y).1 = ang64 A.a2) ∧
  (∀ x y, Inf64 x ∧ NaN64 y ∨ NaN64 x ∧ Inf64 y → NaN64 (f x y).1) ∧
  (∀ x y, F64.Fin64 x → F64.val x = 0 → NaN64 y → (f x y).1 = ang64 A.a2 ∧ NaN64 (f x y).2) ∧
  (∀ x y, ¬ Inf64 x → ¬ Inf64 y → ¬ (F64.Fin64 x ∧ F64.val x = 0) → NaN64 x ∨ NaN64 y →
    NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The promise of `casin` at `2^p` ulp. -/
def CasinSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (sideIm (casinC (c64 (x, y))) (F64.val y) (neg64 y)) p) ∧
  CasinEnds64 (angles64 false) f

/-- The promise of `casinpi` at `2^p` ulp. -/
def CasinpiSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (sideIm (casinpiC (c64 (x, y))) (F64.val y) (neg64 y)) p) ∧
  CasinEnds64 (angles64 true) f

/-- The promise of `cacos` at `2^p` ulp. -/
def CacosSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (sideIm (cacosC (c64 (x, y))) (F64.val y) (!neg64 y)) p) ∧
  CacosEnds64 (angles64 false) f

/-- The promise of `cacospi` at `2^p` ulp. -/
def CacospiSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y →
    CClose64 (f x y) (sideIm (cacospiC (c64 (x, y))) (F64.val y) (!neg64 y)) p) ∧
  CacosEnds64 (angles64 true) f

end Mathri.Complex.Asin
