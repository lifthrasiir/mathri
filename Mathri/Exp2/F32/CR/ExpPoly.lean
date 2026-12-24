/-
A polynomial against `e^(L·r) - 1` near 0 (docs/expf.md), for `L = log 2`, `log 10` or `1` given by a
rational within `2^-120`: the comparison with the Taylor polynomial of degree 9 is one inequality
between polynomials with rational coefficients (`PolyOK`), which FloatLib's `interval` proves for
each instance; the Taylor remainder and the error of `L` add less than `2^-80`
(`expPoly_real`).
-/
module

public import Mathri.IR
public import Mathri.Real.Exp2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.FastM

open Finset

/-- `P` is within `δ` of the Taylor polynomial of degree 9 of `e^(L0·r) - 1` on `|r| ≤ R`. -/
def PolyOK (P : ℝ → ℝ) (L0 R δ : ℝ) : Prop :=
  ∀ r ∈ Set.Icc (-R) R,
    |P r - ∑ m ∈ range 9, (r * L0) ^ (m + 1) / ((m + 1).factorial : ℝ)| ≤ δ

/-- **The polynomial against `e^(L·r) - 1`.** -/
theorem expPoly_real {P : ℝ → ℝ} {L L0 R δ : ℝ} (hP : PolyOK P L0 R δ)
    (hL : |L - L0| ≤ 1 / 2 ^ 120) (hR : R ≤ 1) (hRL : R * |L0| ≤ 1 / 90) {r : ℝ} (hr : |r| ≤ R) :
    |P r - (Real.exp (L * r) - 1)| ≤ δ + 1 / 2 ^ 80 := by
  have hra := abs_le.1 hr
  have hR0 : 0 ≤ R := (abs_nonneg r).trans hr
  have hE := hP r ⟨hra.1, hra.2⟩
  set t := r * L0 with ht
  have hta : |t| ≤ 1 / 90 := by
    rw [ht, abs_mul]
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans hRL
  have hT := Real.exp_bound (x := t) (hta.trans (by norm_num)) (n := 10) (by norm_num)
  have hT' : |t| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / 2 ^ 82 := by
    have : |t| ^ 10 ≤ (1 / 90) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hta 10
    have hf : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) = 11 / 36288000 := by
      simp [Nat.factorial]; norm_num
    rw [hf]
    calc |t| ^ 10 * (11 / 36288000) ≤ (1 / 90) ^ 10 * (11 / 36288000) := by gcongr
      _ ≤ 1 / 2 ^ 82 := by norm_num
  have hsum : ∑ m ∈ range 10, t ^ m / (m.factorial : ℝ) =
      1 + ∑ m ∈ range 9, t ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    rw [sum_range_succ']; simp; ring
  rw [hsum] at hT
  have hd : |r * (L - L0)| ≤ 1 / 2 ^ 120 := by
    rw [abs_mul]
    calc |r| * |L - L0| ≤ 1 * (1 / 2 ^ 120) :=
          mul_le_mul (hr.trans hR) hL (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 120 := one_mul _
  have he1 := Real.abs_exp_sub_one_le (x := r * (L - L0)) (hd.trans (by norm_num))
  have hexp : Real.exp (L * r) = Real.exp t * Real.exp (r * (L - L0)) := by
    rw [← Real.exp_add, ht]; ring_nf
  have het : Real.exp t ≤ 3 := by
    have := Real.exp_le_exp.2 (show t ≤ 1 by linarith only [(abs_le.1 hta).2])
    exact this.trans Real.exp_one_lt_d9.le |>.trans (by norm_num)
  have hdiff : |Real.exp (L * r) - Real.exp t| ≤ 3 * (2 * (1 / 2 ^ 120)) := by
    rw [hexp, show Real.exp t * Real.exp (r * (L - L0)) - Real.exp t =
      Real.exp t * (Real.exp (r * (L - L0)) - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos t)]
    exact mul_le_mul het (he1.trans (by linarith only [hd])) (abs_nonneg _) (by norm_num)
  set S := ∑ m ∈ range 9, t ^ (m + 1) / ((m + 1).factorial : ℝ)
  have e : P r - (Real.exp (L * r) - 1) =
      (P r - S) + ((1 + S) - Real.exp t) + (Real.exp t - Real.exp (L * r)) := by ring
  rw [e]
  have a1 := abs_add_le ((P r - S) + ((1 + S) - Real.exp t)) (Real.exp t - Real.exp (L * r))
  have a2 := abs_add_le (P r - S) ((1 + S) - Real.exp t)
  have b2 : |(1 + S) - Real.exp t| ≤ 1 / 2 ^ 82 := by
    rw [abs_sub_comm]; exact hT.trans hT'
  have b3 : |Real.exp t - Real.exp (L * r)| ≤ 3 * (2 * (1 / 2 ^ 120)) := by
    rw [abs_sub_comm]; exact hdiff
  have : (1 : ℝ) / 2 ^ 82 + 3 * (2 * (1 / 2 ^ 120)) ≤ 1 / 2 ^ 80 := by norm_num
  linarith only [a1, a2, b2, b3, hE, this]

/-- `log 2` against its rational bound `ln2Lo`. -/
theorem ln2_near : |Real.log 2 - ((Mathri.Real.ln2Lo : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have : ((Mathri.Real.ln2Hi : ℚ) : ℝ) - (Mathri.Real.ln2Lo : ℚ) ≤ 1 / 2 ^ 120 := by
    unfold Mathri.Real.ln2Hi Mathri.Real.ln2Lo; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith only [h1, h2, this]

end Mathri.FastM
