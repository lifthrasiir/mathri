/-
The factor of the base-10 logarithms: `LG2 = RN(log10 2)` (`wLg2`), within `2^-58` of `log10 2`
(`lg2w_spec`), and the error of a product by it (`lg_errB`): a kernel of `log2` within
`e·|ℓ2| + 16E` of `ℓ2`, times `LG2` rounded once (within `2^-52` relative and `2E`), is within
`(e + 3·2^-53)·|ℓ2·Λ| + 16E` of `ℓ2·Λ`, `Λ = log10 2`.

`LG2 + LL` (`wLgH`, `wLgL`) is `log10 2` within `2^-108`, for the binary64 programs.
-/
module

public import Mathri.Log10.Real
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The word of `LG2 = RN(log10 2)`. -/
def wLg2 : Nat := 0x3fd34413509f79ff

/-- The value of `wLg2`. -/
def lg2S : ℚ := 5422874305198591 / 2 ^ 54

theorem lg2S_dec : decodes wLg2 lg2S = true := by decide +kernel

/-- `|LG2 - log10 2| ≤ 2^-58`. -/
theorem lg2S_err : |(lg2S : ℝ) - Real.logb 10 2| ≤ 1 / 2 ^ 58 := by
  obtain ⟨h1, h2⟩ := lg2_256
  have hp : (0 : ℝ) < 2 ^ 256 := by positivity
  have a : (lg2S : ℝ) * 2 ^ 256 - 1 / 2 ^ 58 * 2 ^ 256 ≤ lg2N256 := by
    unfold lg2S lg2N256; push_cast; norm_num
  have b : (lg2N256 : ℝ) + 2 ≤ (lg2S : ℝ) * 2 ^ 256 + 1 / 2 ^ 58 * 2 ^ 256 := by
    unfold lg2S lg2N256; push_cast; norm_num
  rw [abs_le]; constructor <;> nlinarith

theorem lg2w_spec : Fin64 (f64w wLg2) ∧ |val (f64w wLg2) - Real.logb 10 2| ≤ 1 / 2 ^ 58 := by
  obtain ⟨f, v⟩ := of_decodes lg2S_dec
  exact ⟨f, by rw [show f64w wLg2 = ExecFloat.Binary.ofNatBits wLg2 from rfl, v]; exact lg2S_err⟩

/-- **The product by `LG2`** on real numbers, for a kernel within `e·|ℓ2| + 16E` of `ℓ2`,
`e ≤ 2^-20`, and `y` within `2^-52·|y2·L| + 2E` of `y2·L`. -/
theorem lg_errB {y2 ℓ2 L Λ y e E : ℝ} (hΛ1 : 30102 / 100000 < Λ) (hΛ2 : Λ < 30104 / 100000)
    (hL : |L - Λ| ≤ 1 / 2 ^ 58) (he0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 20) (hE : 0 ≤ E)
    (hb : |y2 - ℓ2| ≤ e * |ℓ2| + 16 * E)
    (hy : |y - y2 * L| ≤ 1 / 2 ^ 52 * |y2 * L| + 2 * E) :
    |y - ℓ2 * Λ| ≤ (e + 3 * (1 / 2 ^ 53)) * |ℓ2 * Λ| + 16 * E := by
  set a := |ℓ2| with had
  have ha : 0 ≤ a := abs_nonneg _
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have hL0 : 0 < L := by linarith only [l1, hΛ1]
  have hL7 : L ≤ 31 / 100 := by linarith only [l2, hΛ2]
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hy2 : |y2| ≤ a + (e * a + 16 * E) := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2; linarith only [this, hb]
  have hℓΛ : |ℓ2 * Λ| = a * Λ := by rw [abs_mul, abs_of_pos hΛ0]
  rw [hℓΛ]
  have e1 : y - ℓ2 * Λ = (y - y2 * L) + (y2 - ℓ2) * L + ℓ2 * (L - Λ) := by ring
  rw [e1]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hL0, ← had]
  rw [abs_mul, abs_of_pos hL0] at hy
  have hea : e * a ≤ 1 / 2 ^ 20 * a := mul_le_mul_of_nonneg_right he ha
  have hea0 : 0 ≤ e * a := mul_nonneg he0 ha
  -- `L ≤ Λ + 2^-58`
  have hLΛ : L ≤ Λ + 1 / 2 ^ 58 := by linarith only [l2]
  have hy2L : |y2| * L ≤ (a + (e * a + 16 * E)) * L := mul_le_mul_of_nonneg_right hy2 hL0.le
  have hX1 : (a + e * a) * L ≤ (a + e * a) * Λ + (a + e * a) * (1 / 2 ^ 58) :=
    by nlinarith only [hLΛ, ha, hea0]
  have hX2 : 16 * E * L ≤ 16 * E * (31 / 100) := mul_le_mul_of_nonneg_left hL7 (by positivity)
  have t2 : |y2 - ℓ2| * L ≤ (e * a + 16 * E) * L := mul_le_mul_of_nonneg_right hb hL0.le
  have t2' : e * a * L ≤ e * a * Λ + e * a * (1 / 2 ^ 58) := by nlinarith only [hLΛ, hea0]
  have t3 : a * |L - Λ| ≤ a * (1 / 2 ^ 58) := mul_le_mul_of_nonneg_left hL ha
  have haΛ : 30102 / 100000 * a ≤ a * Λ := by nlinarith only [hΛ1, ha]
  have heaΛ : e * a * Λ ≤ 1 / 2 ^ 20 * (a * Λ) := by
    have := mul_le_mul_of_nonneg_right hea hΛ0.le; linarith only [this]
  have hexp : (e + 3 * (1 / 2 ^ 53)) * (a * Λ) = e * a * Λ + 3 * (1 / 2 ^ 53) * (a * Λ) := by ring
  rw [hexp]
  have hsplit : (a + (e * a + 16 * E)) * L = (a + e * a) * L + 16 * E * L := by ring
  have hsplit2 : (e * a + 16 * E) * L = e * a * L + 16 * E * L := by ring
  nlinarith only [hy, hy2L, hX1, hX2, t2, t2', t3, haΛ, heaΛ, hea, hea0, ha, hE, hsplit, hsplit2]

end Mathri.Log10
