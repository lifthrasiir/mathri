/-
The accuracy of the polynomial of `mathri_log2f_cr` and `mathri_logf_cr`: within `2^-50·|w|` of
`log2 (1 + w)` on `|w| ≤ 1/256` (`Mathri.Log2.CPAcc`, from `cpAcc_of_ok`).

The polynomial is compared with `T(w)/L₀`, `T` the Taylor polynomial of degree 9 of `log (1 + w)`
and `L₀ = ln2Lo` (`Mathri.Real.ln2Lo`, within `2^-127` below `log 2`). Their difference is `w·D(w)`
with `D` a polynomial of degree 8 with rational coefficients (`lcpD`), and the check `CPPolyOK`,
`|D| ≤ 2^-50 - 2^-60` on `|w| ≤ 1/256`, is a bound on one polynomial, which FloatLib's `interval`
proves for each instance. The Taylor remainder and the error of `L₀` add less than `2^-60·|w|`.
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Err
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Log2

/-- `(P(w) - T(w)/L₀)/w`, in Horner's form, with `L₀ = ln2Lo`. -/
noncomputable def lcpD (c : CPC) (w : ℝ) : ℝ :=
  let L : ℝ := ((Mathri.Real.ln2Lo : ℚ) : ℝ)
  ((c.c1 : ℝ) - 1 / L) + w * (((c.c2 : ℝ) + 1 / (2 * L)) + w * (((c.c3 : ℝ) - 1 / (3 * L)) +
    w * (((c.c4 : ℝ) + 1 / (4 * L)) + w * (((c.c5 : ℝ) - 1 / (5 * L)) +
    w * (((c.c6 : ℝ) + 1 / (6 * L)) + w * (-(1 / (7 * L)) + w * (1 / (8 * L) +
    w * -(1 / (9 * L)))))))))

/-- **The check of the polynomial**: `|D| ≤ 2^-50 - 2^-60` on `|w| ≤ 1/256`. -/
def CPPolyOK (c : CPC) : Prop :=
  ∀ w ∈ Set.Icc (-(1 / 256 : ℝ)) (1 / 256), |lcpD c w| ≤ 1 / 2 ^ 50 - 1 / 2 ^ 60

/-- `P(w) - T(w)/L₀ = w·D(w)`. -/
private theorem lcpD_eq (c : CPC) (w L : ℝ) (hL : L = ((Mathri.Real.ln2Lo : ℚ) : ℝ)) :
    lcpPolyR c w - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7 -
      w ^ 8 / 8 + w ^ 9 / 9) / L = w * lcpD c w := by
  have hL0 : L ≠ 0 := by rw [hL]; unfold Mathri.Real.ln2Lo; push_cast; norm_num
  unfold lcpPolyR lcpD
  rw [← hL]
  field_simp
  ring

/-- The series of `log (1 + w)` to degree 9. -/
private theorem log_one_add_taylor9 {w : ℝ} (hw : |w| < 1) :
    |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7 -
      w ^ 8 / 8 + w ^ 9 / 9)| ≤ |w| ^ 10 / (1 - |w|) := by
  have h := Mathri.Real.log_one_add_taylor hw 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 3; ring

/-- **The accuracy of the polynomial** from its check. -/
theorem cpAcc_of_ok {c : CPC} (hok : CPPolyOK c) : CPAcc c := by
  intro w hw
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  set L0 : ℝ := ((Mathri.Real.ln2Lo : ℚ) : ℝ) with hL0d
  have hgap : L - L0 ≤ 1 / 2 ^ 127 := by
    have : ((Mathri.Real.ln2Hi : ℚ) : ℝ) - L0 = 1 / 2 ^ 127 := by
      rw [hL0d]; unfold Mathri.Real.ln2Hi Mathri.Real.ln2Lo; push_cast; norm_num
    linarith only [hL2, this]
  have hL00 : 0 ≤ L - L0 := by linarith only [hL1]
  have hL0p : 69 / 100 ≤ L0 := by rw [hL0d]; unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have hLp : 69 / 100 ≤ L := hL0p.trans hL1
  have hw0 := abs_nonneg w
  have hwa := abs_le.1 hw
  have hD := hok w ⟨by linarith only [hwa.1], hwa.2⟩
  set T := w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7 - w ^ 8 / 8 +
    w ^ 9 / 9 with hTd
  have hR := log_one_add_taylor9 (hw.trans_lt (by norm_num))
  set lg := Real.log (1 + w)
  -- `|R| ≤ 2^-70·|w|`
  have hR' : |lg - T| ≤ 1 / 2 ^ 70 * |w| := by
    refine hR.trans ?_
    rw [div_le_iff₀ (by linarith only [hw])]
    have h9 : |w| ^ 9 ≤ (1 / 256) ^ 9 := pow_le_pow_left₀ hw0 hw 9
    have e : |w| ^ 10 = |w| * |w| ^ 9 := by ring
    rw [e]
    have : |w| * |w| ^ 9 ≤ |w| * (1 / 256) ^ 9 := mul_le_mul_of_nonneg_left h9 hw0
    have h2 : 1 / 2 ^ 70 * |w| * (255 / 256) ≤ 1 / 2 ^ 70 * |w| * (1 - |w|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw]) (by positivity)
    have h3 : |w| * (1 / 256) ^ 9 ≤ 1 / 2 ^ 70 * |w| * (255 / 256) := by
      rw [mul_comm (1 / 2 ^ 70 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) hw0
    linarith only [this, h2, h3]
  -- `|log (1 + w)| ≤ 2|w|`, so `|T| ≤ 3|w|`
  have hlg : |lg| ≤ 2 * |w| := by
    obtain ⟨b1, b2⟩ := Mathri.Real.log_bounds (show 0 < 1 + w by linarith only [hwa.1])
    rw [abs_le]
    have h1w : (1 : ℝ) + w ≠ 0 := by linarith only [hwa.1]
    have hq : 1 - 1 / (1 + w) = w / (1 + w) := by
      rw [eq_div_iff h1w, sub_mul, one_div, inv_mul_cancel₀ h1w]; ring
    rw [hq] at b1
    have hw1 : (1 : ℝ) / 2 ≤ 1 + w := by linarith only [hwa.1]
    constructor
    · rcases le_or_gt 0 w with h | h
      · have : 0 ≤ w / (1 + w) := div_nonneg h (by linarith only [hw1])
        linarith only [b1, this, hw0]
      · have : -(2 * |w|) ≤ w / (1 + w) := by
          rw [abs_of_neg h, le_div_iff₀ (by linarith only [hw1])]
          nlinarith only [h, hw1]
        linarith only [b1, this]
    · linarith only [b2, le_abs_self w, hw0]
  have hT3 : |T| ≤ 3 * |w| := by
    have := abs_sub_abs_le_abs_sub T lg
    rw [abs_sub_comm] at hR'

    have h' : 1 / 2 ^ 70 * |w| ≤ |w| := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 70 ≤ 1 by norm_num) hw0
      linarith only [this]
    linarith only [this, hlg, h', hR']
  -- the decomposition
  have hb : Real.logb 2 (1 + w) = lg / L := rfl
  rw [hb]
  have hPD := lcpD_eq c w L0 rfl
  have e : lcpPolyR c w - lg / L =
      (lcpPolyR c w - T / L0) + T * (1 / L0 - 1 / L) + (T - lg) / L := by
    field_simp; ring
  rw [e, hPD]
  have a1 := abs_add_le (w * lcpD c w + T * (1 / L0 - 1 / L)) ((T - lg) / L)
  have a2 := abs_add_le (w * lcpD c w) (T * (1 / L0 - 1 / L))
  have t1 : |w * lcpD c w| ≤ |w| * (1 / 2 ^ 50 - 1 / 2 ^ 60) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hD hw0
  have hinv : |1 / L0 - 1 / L| ≤ 1 / 2 ^ 120 := by
    have e2 : 1 / L0 - 1 / L = (L - L0) / (L0 * L) := by
      field_simp
    have hLL0 : 0 < L0 * L := mul_pos (by linarith only [hL0p]) (by linarith only [hLp])
    rw [e2, abs_div, abs_of_nonneg hL00, abs_of_pos hLL0, div_le_iff₀ hLL0]
    have hLL : (69 / 100) * (69 / 100) ≤ L0 * L := mul_le_mul hL0p hLp (by norm_num) (by linarith)
    have : 1 / 2 ^ 120 * ((69 / 100) * (69 / 100)) ≤ 1 / 2 ^ 120 * (L0 * L) :=
      mul_le_mul_of_nonneg_left hLL (by norm_num)
    linarith only [hgap, this]
  have t2 : |T * (1 / L0 - 1 / L)| ≤ 3 * |w| * (1 / 2 ^ 120) := by
    rw [abs_mul]; exact mul_le_mul hT3 hinv (abs_nonneg _) (by positivity)
  have t3 : |(T - lg) / L| ≤ 2 * (1 / 2 ^ 70 * |w|) := by
    have hL0' : 0 < L := by linarith only [hLp]
    rw [abs_div, abs_of_pos hL0', div_le_iff₀ hL0', abs_sub_comm]
    have : 1 / 2 ^ 70 * |w| * 1 ≤ 2 * (1 / 2 ^ 70 * |w|) * L := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ L by linarith only [hLp])
        (show 0 ≤ 2 * (1 / 2 ^ 70 * |w|) by positivity)
      linarith only [this]
    linarith only [hR', this]
  have h1 : |w| * (1 / 2 ^ 50 - 1 / 2 ^ 60) + 3 * |w| * (1 / 2 ^ 120) + 2 * (1 / 2 ^ 70 * |w|) ≤
      1 / 2 ^ 50 * |w| := by
    have : |w| * (1 / 2 ^ 50 - 1 / 2 ^ 60 + 3 / 2 ^ 120 + 2 / 2 ^ 70) ≤ |w| * (1 / 2 ^ 50) :=
      mul_le_mul_of_nonneg_left (by norm_num) hw0
    linarith only [this]
  linarith only [a1, a2, t1, t2, t3, h1]

end Mathri.Log2
