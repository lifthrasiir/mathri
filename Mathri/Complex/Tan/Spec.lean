/-
The promises of `ctan` and `ctanf`: each part within `2^p` ulp of that of `tan (x + iy)` on every
pair of finite inputs (no binary32 or binary64 is an odd multiple of `π/2`, so there is no pole), and
the special values, which ISO C defines by `ctan z = -i ctanh (iz)`: for `z = x + iy` the parts of
`ctan z` are those of `ctanh (y + ix)` exchanged (`ctanh` is odd and commutes with conjugation).
-/
module

public import Mathri.Complex.Tanh.Spec
import Mathri.Complex.Tanh.Real

@[expose] public section

namespace Mathri.Complex.Tan

open FloatLib.Floats

/-- `ctanf` on zeros, infinities and NaN: `ctanhf` (`Tanh.Ends32`) with the parts exchanged. -/
def Ends32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  Tanh.Ends32 fun x y => (f y x).swap

/-- The promise of `ctanf` at `2^p` ulp. -/
def Spec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → CClose32 (f x y) (Complex.tan (c32 (x, y))) p) ∧
  Ends32 f

theorem Spec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ} (h : Spec32 f m)
    (hmn : m ≤ n) : Spec32 f n := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩

/-- `ctan` on zeros, infinities and NaN. -/
def Ends64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  Tanh.Ends64 fun x y => (f y x).swap

/-- The promise of `ctan` at `2^p` ulp. -/
def Spec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → CClose64 (f x y) (Complex.tan (c64 (x, y))) p) ∧
  Ends64 f

theorem Spec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ} (h : Spec64 f m)
    (hmn : m ≤ n) : Spec64 f n := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩

/-- The parts of `tan (x + iy)` are those of `tanh (y + ix)` exchanged. -/
theorem tan_swap (x y : ℝ) :
    Complex.tan ⟨x, y⟩ = ⟨(Complex.tanh ⟨y, x⟩).im, (Complex.tanh ⟨y, x⟩).re⟩ := by
  have e : (⟨x, y⟩ : ℂ) = (⟨y, -x⟩ : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have e2 : (⟨y, -x⟩ : ℂ) = -(⟨-y, x⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [e, Complex.tan_mul_I, e2, Complex.tanh_neg, Tanh.tanh_parts, Tanh.tanh_parts, Tanh.reT_neg,
    Tanh.imT_neg]
  apply Complex.ext <;> simp

/-- From `ctanhf` to `ctanf`. -/
theorem Spec32.of_tanh {f : Binary32 → Binary32 → Binary32 × Binary32} {p : ℤ}
    (h : Tanh.Spec32 f p) : Spec32 (fun x y => (f y x).swap) p := by
  refine ⟨fun x y hx hy => ?_, h.2⟩
  rw [c32, tan_swap]
  exact ⟨(h.1 y x hy hx).2, (h.1 y x hy hx).1⟩

/-- From `ctanh` to `ctan`. -/
theorem Spec64.of_tanh {f : Binary64 → Binary64 → Binary64 × Binary64} {p : ℤ}
    (h : Tanh.Spec64 f p) : Spec64 (fun x y => (f y x).swap) p := by
  refine ⟨fun x y hx hy => ?_, h.2⟩
  rw [c64, tan_swap]
  exact ⟨(h.1 y x hy hx).2, (h.1 y x hy hx).1⟩

end Mathri.Complex.Tan
