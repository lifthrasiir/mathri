/-
The accuracy of the polynomial of the one-polynomial `asinhf`, `acoshf` and `atanhf`
(`Mathri.Asinh.cpPolyM`): `P(r) = r²·(c2 + c3·r + … + c7·r⁵)` (as a real polynomial; the program evaluates it by Estrin's scheme) against `log(1 + r) - r`, relative
to `r`, on the reduced arguments `-2^-50 ≤ r ≤ 1/128 + 2^-50`.

The polynomial is compared with the Taylor polynomial of degree 14 of `log(1 + r)`. That
comparison, `CPPolyOK`, is a bound on one polynomial with rational coefficients, which FloatLib's
`interval` proves for each instance (`Mathri.Asinh.F32.CR.CellPoly.Inst`); the Taylor remainder
(`Real.abs_log_sub_add_sum_range_le`) adds less than `2^-97·|r|`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Asinh

open Finset

/-- The real value of the polynomial. -/
noncomputable def cpPolyR (c2 c3 c4 c5 c6 c7 r : ℝ) : ℝ :=
  r * r * (c2 + r * (c3 + r * (c4 + r * (c5 + r * (c6 + r * c7)))))

/-- The Taylor polynomial of degree 14 of `log(1 + r)`. -/
noncomputable def cpLogT (r : ℝ) : ℝ := ∑ i ∈ range 14, (-1) ^ i * r ^ (i + 1) / (i + 1)

/-- The polynomial is within `2^-52·|r|` of the Taylor polynomial of `log(1 + r) - r`. -/
def CPPolyOK (c2 c3 c4 c5 c6 c7 : ℚ) : Prop :=
  ∀ r ∈ Set.Icc (-(1 / 2 ^ 50 : ℝ)) (1 / 128 + 1 / 2 ^ 50),
    |cpPolyR (c2 : ℝ) c3 c4 c5 c6 c7 r - (cpLogT r - r)| ≤ |r| / 2 ^ 52

/-- **The polynomial against `log(1 + r) - r`**. -/
theorem cpPoly_real {c2 c3 c4 c5 c6 c7 : ℚ} (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {r : ℝ}
    (h1 : -(1 / 2 ^ 50 : ℝ) ≤ r) (h2 : r ≤ 1 / 128 + 1 / 2 ^ 50) :
    |cpPolyR (c2 : ℝ) c3 c4 c5 c6 c7 r - (Real.log (1 + r) - r)| ≤ |r| / 2 ^ 52 + |r| / 2 ^ 97 := by
  have hr : |r| ≤ 1 / 127 := by rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  have ht := Real.abs_log_sub_add_sum_range_le (x := -r) (by rw [abs_neg]; linarith) 14
  rw [abs_neg, sub_neg_eq_add] at ht
  have hs : ∑ i ∈ range 14, (-r) ^ (i + 1) / (i + 1) = -cpLogT r := by
    unfold cpLogT
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow, pow_succ]; ring
  rw [hs] at ht
  have hl : |cpLogT r - Real.log (1 + r)| ≤ |r| ^ 15 / (1 - |r|) := by
    rw [abs_sub_comm]
    convert ht using 2; ring
  have hb : |r| ^ 15 / (1 - |r|) ≤ |r| / 2 ^ 97 := by
    have ha := abs_nonneg r
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have h14 : |r| ^ 14 ≤ (1 / 127) ^ 14 := pow_le_pow_left₀ ha hr 14
    have : |r| ^ 15 = |r| * |r| ^ 14 := by ring
    rw [this]
    have e : (1 / 127 : ℝ) ^ 14 * 2 ^ 97 ≤ 1 - 1 / 127 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h14 ha]
  have hp := hP r ⟨h1, h2⟩
  calc |cpPolyR (c2 : ℝ) c3 c4 c5 c6 c7 r - (Real.log (1 + r) - r)|
      = |(cpPolyR (c2 : ℝ) c3 c4 c5 c6 c7 r - (cpLogT r - r)) + (cpLogT r - Real.log (1 + r))| := by
        ring_nf
    _ ≤ |cpPolyR (c2 : ℝ) c3 c4 c5 c6 c7 r - (cpLogT r - r)| + |cpLogT r - Real.log (1 + r)| :=
        abs_add_le _ _
    _ ≤ |r| / 2 ^ 52 + |r| / 2 ^ 97 := add_le_add hp (hl.trans hb)

end Mathri.Asinh
