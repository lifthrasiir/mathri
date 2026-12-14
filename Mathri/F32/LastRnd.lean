/-
The last rounding of a binary32 program computed in binary64: a map `R` from binary64 to binary32
that, on a finite binary64 up to the largest finite binary32, gives a finite binary32 at least as
close as rounding to nearest (`NearLast R`). Both the hardware's conversion in round-to-nearest
(`F64.rndF`, `rndF_near`) and the rounding on the words of every mode (`rndWF`, `rndWF_near`) are
such maps, so a proof stated for any `R` serves the program that ends in either.
-/
module

public import Mathri.F32.RndW
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `R` rounds a finite binary64 up to the largest finite binary32 to a finite binary32 at least as
close as `RN`. -/
def NearLast (R : Binary64 → Binary32) : Prop :=
  ∀ ⦃y : Binary64⦄, F64.Fin64 y → |F64.val y| ≤ (Model.posMaxFinite fmt).toReal →
    Fin32 (R y) ∧ |val (R y) - F64.val y| ≤ |Model.roundAt fmt (F64.val y) - F64.val y|

/-- The rounding on the words. -/
theorem rndWF_near : NearLast rndWF := fun _ hy hr => rndWF_spec hy hr

/-- The hardware's conversion, in round-to-nearest. -/
theorem rndF_near : NearLast F64.rndF := fun _ hy hr => by
  obtain ⟨f, e⟩ := F64.rnd_spec_max hy hr
  exact ⟨f, by rw [e]⟩

/-- `rndWF_faithful` for any such `R`. -/
theorem NearLast.faithful {R : Binary64 → Binary32} (hR : NearLast R) {K : Binary64} {F : ℝ}
    (hK : F64.Fin64 K) (hr : |F64.val K| ≤ 16777215 * 2 ^ (104 : ℤ))
    (hb : |F64.val K - F| ≤ 2 ^ (-25 : ℤ) * |F|) :
    Fin32 (R K) ∧ |val (R K) - F| ≤ ulp F := by
  obtain ⟨f, hw⟩ := hR hK (by rw [posMax_eq]; exact hr)
  exact ⟨f, faithful_of_le hw (hb.trans (half_ulp_rel F))⟩

/-- `rndWF_faithful_nonneg` for any such `R`. -/
theorem NearLast.faithful_nonneg {R : Binary64 → Binary32} (hR : NearLast R) {K : Binary64}
    {F c : ℝ} (hK : F64.Fin64 K) (hF0 : 0 ≤ F) (hb : |F64.val K - F| ≤ c * F)
    (hc : c ≤ 1 / 2 ^ 26) (hhi : F64.val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    Fin32 (R K) ∧ |val (R K) - F| ≤ ulp F := by
  have hcF : c * F ≤ F / 2 ^ 26 := by
    have := mul_le_mul_of_nonneg_right hc hF0; linarith only [this]
  have hlo := (abs_le.1 hb).1
  refine hR.faithful hK ?_ ?_
  · rw [abs_of_nonneg (by linarith only [hlo, hcF, hF0])]
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]; linarith only [hhi]
  · rw [abs_of_nonneg hF0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    linarith only [hb, hcF, hF0]

end Mathri.F32
