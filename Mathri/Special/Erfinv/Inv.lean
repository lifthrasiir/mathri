/-
`erfc⁻¹`, the inverse of the complementary error function, on `(0, 2)`: `erf⁻¹ (1 - u)`
(`FloatLib.Numerics.erfInv`, the inverse of the integral `erf`).
-/
module

public import FloatLib.Numerics.SpecialFunctions.ErfInv

@[expose] public section

namespace Mathri.Special.Erfinv

open FloatLib.Numerics

/-- The inverse of `erfc`: `erfc (erfcInv u) = u` for `0 < u < 2` (`erfc_erfcInv`), and
`erfcInv (erfc x) = x` everywhere (`erfcInv_erfc`). -/
noncomputable def erfcInv (u : ℝ) : ℝ := erfInv (1 - u)

theorem erfc_erfcInv {u : ℝ} (h0 : 0 < u) (h2 : u < 2) : erfc (erfcInv u) = u := by
  unfold erfc erfcInv
  rw [erf_erfInv (abs_lt.2 ⟨by linarith, by linarith⟩)]; ring

theorem erfcInv_erfc (x : ℝ) : erfcInv (erfc x) = x := by
  unfold erfc erfcInv; rw [sub_sub_cancel, erfInv_erf]

/-- `erfc⁻¹ (2 - u) = -erfc⁻¹ u`. -/
theorem erfcInv_two_sub {u : ℝ} (h0 : 0 < u) (h2 : u < 2) : erfcInv (2 - u) = -erfcInv u := by
  unfold erfcInv
  rw [← erfInv_neg (abs_lt.2 ⟨by linarith, by linarith⟩)]; congr 1; ring

end Mathri.Special.Erfinv
