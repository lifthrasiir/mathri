/-
The promises of the complex `sin` and `cos` (`csinf`, `ccosf`, `csin`, `ccos`).

ISO C23, G.6 defines them through the hyperbolic functions, `csin(z) = -i csinh(iz)` and
`ccos(z) = ccosh(iz)`, their special values included. With the parity and the conjugate symmetry of
`csinh`,

    csin(x + iy) = b + ia   where a + ib = csinh(y + ix),      ccos(x + iy) = ccosh(-y + ix),

so that the special values are those of `Mathri.Complex.Sinh.Spec`, read through these. Each part is
within `2^p` ulp of the part of the exact value at every finite argument.
-/
module

public import Mathri.Complex.Sinh.Spec

@[expose] public section

namespace Mathri.Complex.Sin

open FloatLib.Floats Mathri.Complex

/-- The promise of `csinf` at `2^p` ulp. -/
def CsinSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → CClose32 (f x y) (Complex.sin (c32 (x, y))) p) ∧
  Sinh.CsinhEnds32 (fun y x => (f x y).swap)

/-- The promise of `ccosf` at `2^p` ulp. -/
def CcosSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → CClose32 (f x y) (Complex.cos (c32 (x, y))) p) ∧
  Sinh.CcoshEnds32 (fun y x => f x (-y))

/-- The promise of `csin` at `2^p` ulp. -/
def CsinSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → CClose64 (f x y) (Complex.sin (c64 (x, y))) p) ∧
  Sinh.CsinhEnds64 (fun y x => (f x y).swap)

/-- The promise of `ccos` at `2^p` ulp. -/
def CcosSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → CClose64 (f x y) (Complex.cos (c64 (x, y))) p) ∧
  Sinh.CcoshEnds64 (fun y x => f x (-y))

end Mathri.Complex.Sin
