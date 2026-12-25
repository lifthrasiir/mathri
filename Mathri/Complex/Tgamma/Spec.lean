/-
The promise of `ctgamma`, the gamma function of a complex argument (Mathlib's `Complex.Gamma`).

The error grows with the condition `κ = |z|·|log z|` (`kap`): on finite `z`, no pole, with `κ ≤ 2^40`,
each part is within `2^p·(1 + κ)` binary64 ulp, or `2^p + κ·2^-20` binary32 ulp, of the modulus of the
exact result (`Mathri.Complex.NClose64`). Nothing is said of a larger `κ`. The functions have the suffix
`_pnNk`, for `2^N·(1 + κ)` ulp of the modulus; the binary32 promise is stronger than that.

ISO C reserves the name `ctgamma`, but no standard has the function, nor special values for it. Here:
* on the real axis, `y = ±0`, the real part is that of the real `tgamma`, correctly rounded in
  binary64, and the imaginary part is `y`: `Γ` of the conjugate is the conjugate. This includes
  `+∞ ± i0`, giving itself;
* at the pole `±0 ± i0`: `±∞ + i NaN`, with the sign of `x`, as `tgamma` (divide-by-zero is raised); at
  a negative integer or `-∞` with `y = ±0`: NaN + i NaN, as `tgamma` (invalid is raised);
* `-∞ + iy` for a `y` that is no NaN and not 0, and `x ± i∞` for a finite `x`: `+0 + i0`, the limit;
* `+∞ + iy` for a finite `y ≠ 0`: `+∞ + i NaN`, an infinity of unknown argument;
* `+∞ ± i∞` and any other NaN: NaN + i NaN.
-/
module

public import Mathri.Complex.Norm
public import Mathri.Complex.Log.Spec
public import Mathri.Tgamma.Spec
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace Mathri.Complex.Tgamma

open FloatLib.Floats
open Mathri.Complex.Log (isNegZero32 isNegZero64)
open _root_.Mathri.Tgamma (Reg)

/-- The condition `|z|·|log z|`. -/
noncomputable def kap (z : ℂ) : ℝ := ‖z‖ * ‖Complex.log z‖

theorem kap_nonneg (z : ℂ) : 0 ≤ kap z := mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-! ## binary64 -/

/-- The finite arguments but the poles, for an accuracy `e κ` in binary64 ulps of the modulus. -/
def GammaMain64 (f : Binary64 → Binary64 → Binary64 × Binary64) (e : ℝ → ℝ) : Prop :=
  ∀ x y, F64.Fin64 x → F64.Fin64 y → (F64.val y = 0 → Reg (F64.val x)) → kap (c64 (x, y)) ≤ 2 ^ 40 →
    NClose64 (f x y) (Complex.Gamma (c64 (x, y))) (e (kap (c64 (x, y))))

/-- The real axis, `y = ±0`. -/
def GammaReal64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ x y, F64.Fin64 y → F64.val y = 0 →
    (F64.Fin64 x → Reg (F64.val x) → F64.RN64 (f x y).1 (Real.Gamma (F64.val x)) ∧ (f x y).2 = y) ∧
    (x = F64.inf64 → f x y = (F64.inf64, y)) ∧
    (F64.Fin64 x → F64.val x = 0 →
      (f x y).1 = (if isNegZero64 x = true then F64.ninf64 else F64.inf64) ∧ NaN64 (f x y).2) ∧
    ((F64.Fin64 x ∧ ∃ n : ℕ, 0 < n ∧ F64.val x = -(n : ℝ)) ∨ x = F64.ninf64 ∨ NaN64 x →
      NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- An infinity or a NaN, off the real axis. -/
def GammaEnds64 (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ y, F64.Fin64 y → F64.val y ≠ 0 →
    ((f F64.inf64 y).1 = F64.inf64 ∧ NaN64 (f F64.inf64 y).2) ∧
      f F64.ninf64 y = (F64.zero64, F64.zero64)) ∧
  (∀ x y, Inf64 y → (F64.Fin64 x ∨ x = F64.ninf64 → f x y = (F64.zero64, F64.zero64)) ∧
    (x = F64.inf64 → NaN64 (f x y).1 ∧ NaN64 (f x y).2)) ∧
  (∀ x y, NaN64 x ∨ NaN64 y → NaN64 (f x y).1 ∧ NaN64 (f x y).2)

/-- The promise of `ctgamma`. -/
def CtgammaSpec64 (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  GammaMain64 f (fun κ => 2 ^ p * (1 + κ)) ∧ GammaReal64 f ∧ GammaEnds64 f

/-! ## binary32 -/

/-- As `GammaMain64`. -/
def GammaMain32 (f : Binary32 → Binary32 → Binary32 × Binary32) (e : ℝ → ℝ) : Prop :=
  ∀ x y, F32.Fin32 x → F32.Fin32 y → (F32.val y = 0 → Reg (F32.val x)) → kap (c32 (x, y)) ≤ 2 ^ 40 →
    NClose32 (f x y) (Complex.Gamma (c32 (x, y))) (e (kap (c32 (x, y))))

/-- As `GammaReal64`, without the correct rounding. -/
def GammaReal32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  ∀ x y, F32.Fin32 y → F32.val y = 0 →
    (F32.Fin32 x → Reg (F32.val x) → (f x y).2 = y) ∧
    (x = F32.inf32 → f x y = (F32.inf32, y)) ∧
    (F32.Fin32 x → F32.val x = 0 →
      (f x y).1 = (if isNegZero32 x = true then F32.ninf32 else F32.inf32) ∧ NaN32 (f x y).2) ∧
    ((F32.Fin32 x ∧ ∃ n : ℕ, 0 < n ∧ F32.val x = -(n : ℝ)) ∨ x = F32.ninf32 ∨ NaN32 x →
      NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- As `GammaEnds64`. -/
def GammaEnds32 (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ y, F32.Fin32 y → F32.val y ≠ 0 →
    ((f F32.inf32 y).1 = F32.inf32 ∧ NaN32 (f F32.inf32 y).2) ∧
      f F32.ninf32 y = (F32.zero32, F32.zero32)) ∧
  (∀ x y, Inf32 y → (F32.Fin32 x ∨ x = F32.ninf32 → f x y = (F32.zero32, F32.zero32)) ∧
    (x = F32.inf32 → NaN32 (f x y).1 ∧ NaN32 (f x y).2)) ∧
  (∀ x y, NaN32 x ∨ NaN32 y → NaN32 (f x y).1 ∧ NaN32 (f x y).2)

/-- The promise of `ctgammaf`. -/
def CtgammaSpec32 (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  GammaMain32 f (fun κ => 2 ^ p + κ * 2 ^ (-20 : ℤ)) ∧ GammaReal32 f ∧ GammaEnds32 f

/-! ## A stronger promise implies a weaker one -/

theorem CtgammaSpec64.mono {f : Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ}
    (h : CtgammaSpec64 f m) (hmn : m ≤ n) : CtgammaSpec64 f n :=
  ⟨fun x y hx hy hr hκ => (h.1 x y hx hy hr hκ).mono
    (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
      (by linarith only [kap_nonneg (c64 (x, y))])), h.2⟩

theorem CtgammaSpec32.mono {f : Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ}
    (h : CtgammaSpec32 f m) (hmn : m ≤ n) : CtgammaSpec32 f n :=
  ⟨fun x y hx hy hr hκ => (h.1 x y hx hy hr hκ).mono
    (add_le_add_left (zpow_le_zpow_right₀ (by norm_num) hmn) _), h.2⟩

end Mathri.Complex.Tgamma
