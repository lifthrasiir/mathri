/-
The weaker promise of the complex functions whose parts can cancel to values nobody can bound from
below (`cexpm1`, `cpow`, …): the error of each part is measured in ulps of the modulus of the exact
result, not of that part. A part far smaller than the other one may have no correct digit.

`NClose32 w v e`, `NClose64 w v e`: each part of `w` is within `e` ulp of `|v|` of the part of `v`, or
an infinity where a value that near is beyond the largest finite one. Such functions have the suffix
`_pnN` instead of `_peN` (`e = 2^N`), or `_pnNk` where `e` grows with the condition of the function
(`Mathri.Complex.Pow.Spec`).
-/
module

public import Mathri.Complex.Basic

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats

/-- Within `e` of `r`, or an infinity where some real within `e` of `r` is beyond the largest finite
value on its side. -/
def Within32 (z : Binary32) (r e : ℝ) : Prop :=
  (F32.Fin32 z ∧ |F32.val z - r| ≤ e) ∨ (z = F32.inf32 ∧ max32 < r + e) ∨
    (z = F32.ninf32 ∧ max32 < -r + e)

/-- As `Within32`, binary64. -/
def Within64 (z : Binary64) (r e : ℝ) : Prop :=
  (F64.Fin64 z ∧ |F64.val z - r| ≤ e) ∨ (z = F64.inf64 ∧ F64.max64 < r + e) ∨
    (z = F64.ninf64 ∧ F64.max64 < -r + e)

/-- Each part within `e` binary32 ulp of the modulus. -/
def NClose32 (w : Binary32 × Binary32) (v : ℂ) (e : ℝ) : Prop :=
  Within32 w.1 v.re (e * F32.ulp ‖v‖) ∧ Within32 w.2 v.im (e * F32.ulp ‖v‖)

/-- Each part within `e` binary64 ulp of the modulus. -/
def NClose64 (w : Binary64 × Binary64) (v : ℂ) (e : ℝ) : Prop :=
  Within64 w.1 v.re (e * F64.ulp ‖v‖) ∧ Within64 w.2 v.im (e * F64.ulp ‖v‖)

theorem Within32.mono {z : Binary32} {r a b : ℝ} (h : Within32 z r a) (hab : a ≤ b) :
    Within32 z r b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hab⟩
  · exact .inr (.inl ⟨h1, by linarith only [h2, hab]⟩)
  · exact .inr (.inr ⟨h1, by linarith only [h2, hab]⟩)

theorem Within64.mono {z : Binary64} {r a b : ℝ} (h : Within64 z r a) (hab : a ≤ b) :
    Within64 z r b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hab⟩
  · exact .inr (.inl ⟨h1, by linarith only [h2, hab]⟩)
  · exact .inr (.inr ⟨h1, by linarith only [h2, hab]⟩)

theorem NClose32.mono {w : Binary32 × Binary32} {v : ℂ} {a b : ℝ} (h : NClose32 w v a)
    (hab : a ≤ b) : NClose32 w v b :=
  have := mul_le_mul_of_nonneg_right hab (ulp32_nonneg ‖v‖)
  ⟨h.1.mono this, h.2.mono this⟩

theorem NClose64.mono {w : Binary64 × Binary64} {v : ℂ} {a b : ℝ} (h : NClose64 w v a)
    (hab : a ≤ b) : NClose64 w v b :=
  have := mul_le_mul_of_nonneg_right hab (ulp64_nonneg ‖v‖)
  ⟨h.1.mono this, h.2.mono this⟩

end Mathri.Complex
