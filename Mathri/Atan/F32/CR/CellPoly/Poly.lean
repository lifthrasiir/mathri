/-
The polynomial of `mathri_atanf_cr` against the arctangent: for `|h| ≤ 1/63`,
`|h·(1 + P(h)) - arctan h| ≤ 2^-55·|h|` (`acpPoly_acc`), `P(h) = h²·(c2 + h²·(c4 + h²·c6))`.

The polynomial is compared with the series of `arctan h` to degree 9. That comparison,
`ACPPolyOK`, is a bound on one polynomial in `s = h²` with rational coefficients, which FloatLib's
`interval` proves for each instance; the remainder of the series adds less than `2^-59`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Eval
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real

set_option exponentiation.threshold 2000

/-- `h·(1 + P(h))` less the series of `arctan h` to degree 9 is `h·E(h²)`; `E` is within `2^-56`
of `0` on `0 ≤ s ≤ 1/3969`. -/
def ACPPolyOK (c2 c4 c6 : ℚ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3969),
    |((c2 : ℝ) + 1 / 3) * s + ((c4 : ℝ) - 1 / 5) * s ^ 2 + ((c6 : ℝ) + 1 / 7) * s ^ 3 - s ^ 4 / 9| ≤
      1 / 2 ^ 56

private theorem atan_series9 {h : ℝ} (hh : |h| < 1) :
    |arctan h - (h - h ^ 3 / 3 + h ^ 5 / 5 - h ^ 7 / 7 + h ^ 9 / 9)| ≤
      |h| * (h ^ 2) ^ 5 / (1 - h ^ 2) := by
  have e := Mathri.Real.atan_series_err hh 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e
  norm_num at e
  convert e using 3; ring

/-- **The polynomial against the arctangent** on `|h| ≤ 1/63`. -/
theorem acpPoly_acc {c2 c4 c6 : ℚ} (hP : ACPPolyOK c2 c4 c6) {h : ℝ} (hh : |h| ≤ 1 / 63) :
    |h * (1 + acpPolyR c2 c4 c6 h) - arctan h| ≤ 1 / 2 ^ 55 * |h| := by
  have hs0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hs1 : h ^ 2 ≤ 1 / 3969 := by
    rw [← sq_abs]
    have := abs_nonneg h
    nlinarith only [hh, this]
  have hE := hP (h ^ 2) ⟨hs0, hs1⟩
  have hser := atan_series9 (lt_of_le_of_lt hh (by norm_num))
  have e : h * (1 + acpPolyR c2 c4 c6 h) - arctan h =
      h * (((c2 : ℝ) + 1 / 3) * h ^ 2 + ((c4 : ℝ) - 1 / 5) * (h ^ 2) ^ 2 +
        ((c6 : ℝ) + 1 / 7) * (h ^ 2) ^ 3 - (h ^ 2) ^ 4 / 9) -
      (arctan h - (h - h ^ 3 / 3 + h ^ 5 / 5 - h ^ 7 / 7 + h ^ 9 / 9)) := by
    unfold acpPolyR; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h1 : |h| * |((c2 : ℝ) + 1 / 3) * h ^ 2 + ((c4 : ℝ) - 1 / 5) * (h ^ 2) ^ 2 +
      ((c6 : ℝ) + 1 / 7) * (h ^ 2) ^ 3 - (h ^ 2) ^ 4 / 9| ≤ |h| * (1 / 2 ^ 56) :=
    mul_le_mul_of_nonneg_left hE (abs_nonneg h)
  have h2 : |h| * (h ^ 2) ^ 5 / (1 - h ^ 2) ≤ |h| * (1 / 2 ^ 56) := by
    rw [div_le_iff₀ (by linarith only [hs1]), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg h)
    have h5 : (h ^ 2) ^ 5 ≤ (1 / 3969) ^ 5 := pow_le_pow_left₀ hs0 hs1 5
    have : (1 / 3969 : ℝ) ^ 5 ≤ 1 / 2 ^ 56 * (1 - 1 / 3969) := by norm_num
    nlinarith only [h5, this, hs1]
  linarith only [h1, h2, hser]

end Mathri.Atan
