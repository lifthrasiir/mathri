/-
The promises of `ctanpi` and `ctanpif`: each part within `2^p` ulp of that of `tan (π(x + iy))` on
every pair of finite inputs but the poles `x = n + 1/2`, `y = ±0`.

No standard gives the special values of these functions. They are those of `ctan` (ISO C, through
`ctan z = -i ctanh (iz)`: `Mathri.Complex.Tan.Spec`) with `sin 2πx` for `sin 2x`, and on the real axis
those of the real `tanPi` (IEEE 754-2019, 9.2): the poles give `+∞` for an even `n` and `-∞` for an odd
one, with the divide-by-zero flag, and the zero `y` as the imaginary part. The real part is a zero
wherever `sin 2πx` is, at every integer and half-integer `x` off the poles.
-/
module

public import Mathri.Complex.Word
public import Mathri.Complex.Tan.Spec
import Mathri.Complex.Pi.Trig

@[expose] public section

namespace Mathri.Complex.Tanpi

open FloatLib.Floats

/-- The special values of `ctanpif`, as those of `tanh (π(u + iv))` (`f u v`), whose parts are the
parts of `tan (π(v + iu))` exchanged. -/
def TanhEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ u v : Binary32, F32.Fin32 u → F32.val u = 0 → (f u v).1 = u) ∧
  (∀ u v : Binary32, F32.Fin32 v → F32.val v = 0 → (f u v).2 = v) ∧
  -- the poles
  (∀ u v : Binary32, F32.Fin32 u → F32.val u = 0 → F32.Fin32 v → ∀ n : ℤ, F32.val v = n + 1 / 2 →
    (f u v).2 = if Even n then F32.inf32 else F32.ninf32) ∧
  -- the other zeros
  (∀ u v : Binary32, F32.Fin32 u → F32.Fin32 v → ∀ n : ℤ,
    (F32.val v = n ∨ F32.val u ≠ 0 ∧ F32.val v = n + 1 / 2) →
      F32.Fin32 (f u v).2 ∧ F32.val (f u v).2 = 0) ∧
  -- `v` infinite or NaN
  (∀ u v : Binary32, F32.Fin32 u → ¬ F32.Fin32 v →
    (F32.val u ≠ 0 → NaN32 (f u v).1) ∧ NaN32 (f u v).2) ∧
  -- `u = ±∞`
  (∀ u v : Binary32, Inf32 u →
    (f u v).1 = (if u = F32.inf32 then ExecFloat.Binary.ofNatBits 0x3f800000
      else ExecFloat.Binary.ofNatBits 0xbf800000) ∧
    (F32.Fin32 v → F32.val v ≠ 0 →
      (f u v).2 = zeroOf32 (Real.sin (2 * (Real.pi * F32.val v)))) ∧
    (¬ F32.Fin32 v → (f u v).2 = F32.zero32)) ∧
  -- `u` NaN
  (∀ u v : Binary32, NaN32 u →
    NaN32 (f u v).1 ∧ (¬ (F32.Fin32 v ∧ F32.val v = 0) → NaN32 (f u v).2))

/-- The promise of `ctanpif` at `2^p` ulp. -/
def Spec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y →
    ¬ (F32.val y = 0 ∧ ∃ n : ℤ, F32.val x = n + 1 / 2) →
      CClose32 (f x y) (Complex.tan (Real.pi * c32 (x, y))) p) ∧
  TanhEnds32 fun u v => (f v u).swap

theorem Spec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ} (h : Spec32 f m)
    (hmn : m ≤ n) : Spec32 f n := ⟨fun x y hx hy hp => (h.1 x y hx hy hp).mono hmn, h.2⟩

/-- `ctanpif` from `tanh (π(u + iv))`. -/
theorem Spec32.of_tanh {g : Binary32 → Binary32 → Binary32 × Binary32} {p : ℤ}
    (h1 : ∀ u v : Binary32, F32.Fin32 u → F32.Fin32 v →
      ¬ (F32.val u = 0 ∧ ∃ n : ℤ, F32.val v = n + 1 / 2) →
        CClose32 (g u v) (Complex.tanh ⟨Real.pi * F32.val u, Real.pi * F32.val v⟩) p)
    (h2 : TanhEnds32 g) : Spec32 (fun x y => (g y x).swap) p := by
  refine ⟨fun x y hx hy hp => ?_, h2⟩
  have h := h1 y x hy hx hp
  unfold CClose32 c32
  rw [Pi.pi_mk, Tan.tan_swap]
  exact ⟨h.2, h.1⟩

/-- The special values of `ctanpi`, as those of `tanh (π(u + iv))` (`f u v`), whose parts are the
parts of `tan (π(v + iu))` exchanged. -/
def TanhEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ u v : Binary64, F64.Fin64 u → F64.val u = 0 → (f u v).1 = u) ∧
  (∀ u v : Binary64, F64.Fin64 v → F64.val v = 0 → (f u v).2 = v) ∧
  -- the poles
  (∀ u v : Binary64, F64.Fin64 u → F64.val u = 0 → F64.Fin64 v → ∀ n : ℤ, F64.val v = n + 1 / 2 →
    (f u v).2 = if Even n then F64.inf64 else F64.ninf64) ∧
  -- the other zeros
  (∀ u v : Binary64, F64.Fin64 u → F64.Fin64 v → ∀ n : ℤ,
    (F64.val v = n ∨ F64.val u ≠ 0 ∧ F64.val v = n + 1 / 2) →
      F64.Fin64 (f u v).2 ∧ F64.val (f u v).2 = 0) ∧
  -- `v` infinite or NaN
  (∀ u v : Binary64, F64.Fin64 u → ¬ F64.Fin64 v →
    (F64.val u ≠ 0 → NaN64 (f u v).1) ∧ NaN64 (f u v).2) ∧
  -- `u = ±∞`
  (∀ u v : Binary64, Inf64 u →
    (f u v).1 = (if u = F64.inf64 then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else ExecFloat.Binary.ofNatBits 0xbff0000000000000) ∧
    (F64.Fin64 v → F64.val v ≠ 0 →
      (f u v).2 = zeroOf64 (Real.sin (2 * (Real.pi * F64.val v)))) ∧
    (¬ F64.Fin64 v → (f u v).2 = F64.zero64)) ∧
  -- `u` NaN
  (∀ u v : Binary64, NaN64 u →
    NaN64 (f u v).1 ∧ (¬ (F64.Fin64 v ∧ F64.val v = 0) → NaN64 (f u v).2))

/-- The promise of `ctanpi` at `2^p` ulp. -/
def Spec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y →
    ¬ (F64.val y = 0 ∧ ∃ n : ℤ, F64.val x = n + 1 / 2) →
      CClose64 (f x y) (Complex.tan (Real.pi * c64 (x, y))) p) ∧
  TanhEnds64 fun u v => (f v u).swap

theorem Spec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ} (h : Spec64 f m)
    (hmn : m ≤ n) : Spec64 f n := ⟨fun x y hx hy hp => (h.1 x y hx hy hp).mono hmn, h.2⟩

/-- `ctanpi` from `tanh (π(u + iv))`. -/
theorem Spec64.of_tanh {g : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (h1 : ∀ u v : Binary64, F64.Fin64 u → F64.Fin64 v →
      ¬ (F64.val u = 0 ∧ ∃ n : ℤ, F64.val v = n + 1 / 2) →
        CClose64 (g u v) (Complex.tanh ⟨Real.pi * F64.val u, Real.pi * F64.val v⟩) p)
    (h2 : TanhEnds64 g) : Spec64 (fun x y => (g y x).swap) p := by
  refine ⟨fun x y hx hy hp => ?_, h2⟩
  have h := h1 y x hy hx hp
  unfold CClose64 c64
  rw [Pi.pi_mk, Tan.tan_swap]
  exact ⟨h.2, h.1⟩

end Mathri.Complex.Tanpi
