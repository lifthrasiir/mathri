/-
The accuracy of the polynomial of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` against
`2^r - 1` on `0 ≤ r ≤ 1/64 + 2^-20` (`hcpPoly_real`):

    |P(r) - (2^r - 1)| ≤ 2^-50·(2^r - 1)     from r = 2^-12 up,
    |P(r) - (2^r - 1)| ≤ 2^-59               below.

The polynomial is compared with the Taylor polynomial `T(r)` of degree 9 of `exp(r·L₀) - 1`,
`L₀ = ln2Lo` (`Mathri.Real.ln2Lo`, within `2^-127` below `log 2`). That comparison, `HPolyOK`, is a
bound on polynomials with rational coefficients, which FloatLib's `interval` proves for each
instance: on the upper part through `P(r) - T(r) = r·D(r)` (`hcpPolyD`). The Taylor remainder and
the error of `L₀` add less than `2^-85`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.HornerF
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Finset

set_option exponentiation.threshold 2000

/-- The Taylor polynomial of degree 9 of `exp(r·L₀) - 1`. -/
noncomputable def hcpT9 (r : ℝ) : ℝ :=
  ∑ m ∈ range 9, (r * ((Mathri.Real.ln2Lo : ℚ) : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)

/-- `(P(r) - T(r))/r` as a polynomial. -/
noncomputable def hcpPolyD (c1 c2 c3 c4 c5 c6 r : ℝ) : ℝ :=
  let L := ((Mathri.Real.ln2Lo : ℚ) : ℝ)
  (c1 - L) + (c2 - L ^ 2 / 2) * r + (c3 - L ^ 3 / 6) * r ^ 2 + (c4 - L ^ 4 / 24) * r ^ 3 +
    (c5 - L ^ 5 / 120) * r ^ 4 + (c6 - L ^ 6 / 720) * r ^ 5 - L ^ 7 / 5040 * r ^ 6 -
    L ^ 8 / 40320 * r ^ 7 - L ^ 9 / 362880 * r ^ 8

theorem hcpPolyD_eq (c1 c2 c3 c4 c5 c6 r : ℝ) :
    hcpPolyR c1 c2 c3 c4 c5 c6 r - hcpT9 r = r * hcpPolyD c1 c2 c3 c4 c5 c6 r := by
  simp only [hcpPolyR, hcpT9, hcpPolyD, sum_range_succ, sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- The obligations of the polynomial: `|D| ≤ (2^-50 - 2^-60)·L₀` above `2^-12`,
`|P - T| ≤ 2^-59 - 2^-64` below. -/
def HPolyOK (c1 c2 c3 c4 c5 c6 : ℚ) : Prop :=
  (∀ r ∈ Set.Icc (1 / 2 ^ 12 : ℝ) (1 / 64 + 1 / 2 ^ 20),
    |hcpPolyD (c1 : ℝ) c2 c3 c4 c5 c6 r| ≤ (1 / 2 ^ 50 - 1 / 2 ^ 60) *
      ((Mathri.Real.ln2Lo : ℚ) : ℝ)) ∧
  (∀ r ∈ Set.Icc (0 : ℝ) (1 / 2 ^ 12),
    |hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 r - hcpT9 r| ≤ 1 / 2 ^ 59 - 1 / 2 ^ 64)

/-- `T(r)` against `2^r - 1`, for `0 ≤ r ≤ 1/63`. -/
theorem hcpT9_err {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 63) :
    |hcpT9 r - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 85 := by
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2
  set L0 : ℝ := ((Mathri.Real.ln2Lo : ℚ) : ℝ) with hL0d
  have hgap : L - L0 ≤ 1 / 2 ^ 127 := by
    have : ((Mathri.Real.ln2Hi : ℚ) : ℝ) - L0 = 1 / 2 ^ 127 := by
      rw [hL0d]; unfold Mathri.Real.ln2Hi Mathri.Real.ln2Lo; push_cast; norm_num
    linarith only [hL2, this]
  have hL00 : 0 ≤ L - L0 := by linarith only [hL1]
  have hL0p : 0 < L0 := by rw [hL0d]; unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have hL0h : L0 ≤ 7 / 10 := by rw [hL0d]; unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have hra : |r| ≤ 1 / 63 := by rw [abs_of_nonneg hr0]; exact hr
  set t := r * L0 with ht
  have hta : |t| ≤ 1 / 90 := by
    rw [ht, abs_mul, abs_of_pos hL0p]
    calc |r| * L0 ≤ 1 / 63 * (7 / 10) := mul_le_mul hra hL0h hL0p.le (by norm_num)
      _ ≤ 1 / 90 := by norm_num
  have hT := Real.exp_bound (x := t) (hta.trans (by norm_num)) (n := 10) (by norm_num)
  have hT' : |t| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / 2 ^ 86 := by
    have : |t| ^ 10 ≤ (1 / 90) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hta 10
    have hf : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) = 11 / 36288000 := by
      simp [Nat.factorial]; norm_num
    rw [hf]
    calc |t| ^ 10 * (11 / 36288000) ≤ (1 / 90) ^ 10 * (11 / 36288000) := by gcongr
      _ ≤ 1 / 2 ^ 86 := by norm_num
  have hsum : ∑ m ∈ range 10, t ^ m / (m.factorial : ℝ) =
      1 + ∑ m ∈ range 9, t ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    rw [sum_range_succ']; simp; ring
  rw [hsum] at hT
  have hd : |r * (L - L0)| ≤ 1 / 63 * (1 / 2 ^ 127) := by
    rw [abs_mul]; exact mul_le_mul hra (by rw [abs_of_nonneg hL00]; exact hgap) (abs_nonneg _)
      (by norm_num)
  have he1 := Real.abs_exp_sub_one_le (x := r * (L - L0)) (hd.trans (by norm_num))
  have hexp : Real.exp (r * L) = Real.exp t * Real.exp (r * (L - L0)) := by
    rw [← Real.exp_add, ht]; ring_nf
  have het : Real.exp t ≤ 2 := by
    have := Real.exp_le_exp.2 (show t ≤ 1 / 2 by linarith only [(abs_le.1 hta).2])
    exact this.trans (by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)])
  have hdiff : |Real.exp (r * L) - Real.exp t| ≤ 2 * (2 * (1 / 63 * (1 / 2 ^ 127))) := by
    rw [hexp, show Real.exp t * Real.exp (r * (L - L0)) - Real.exp t =
      Real.exp t * (Real.exp (r * (L - L0)) - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos t)]
    exact mul_le_mul het (he1.trans (by linarith only [hd])) (abs_nonneg _) (by norm_num)
  rw [Mathri.Real.two_rpow_eq]
  set S := ∑ m ∈ range 9, t ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hS : hcpT9 r = S := rfl
  rw [hS]
  have e : S - (Real.exp (r * L) - 1) = ((1 + S) - Real.exp t) + (Real.exp t - Real.exp (r * L)) := by
    ring
  rw [e]
  have a1 := abs_add_le ((1 + S) - Real.exp t) (Real.exp t - Real.exp (r * L))
  have b2 : |(1 + S) - Real.exp t| ≤ 1 / 2 ^ 86 := by
    rw [abs_sub_comm]; exact hT.trans hT'
  have b3 : |Real.exp t - Real.exp (r * L)| ≤ 2 * (2 * (1 / 63 * (1 / 2 ^ 127))) := by
    rw [abs_sub_comm]; exact hdiff
  have : (1 : ℝ) / 2 ^ 87 + 2 * (2 * (1 / 63 * (1 / 2 ^ 127))) ≤ 1 / 2 ^ 85 := by norm_num
  linarith only [a1, b2, b3, this]

/-- `2^r - 1 ≥ r·L₀` for `r ≥ 0`. -/
theorem hcp_two_rpow_ge {r : ℝ} (hr0 : 0 ≤ r) :
    r * ((Mathri.Real.ln2Lo : ℚ) : ℝ) ≤ (2 : ℝ) ^ r - 1 := by
  obtain ⟨hL1, -⟩ := Mathri.Real.ln2_mem
  rw [Mathri.Real.two_rpow_eq]
  have h := Real.add_one_le_exp (r * Real.log 2)
  have : r * ((Mathri.Real.ln2Lo : ℚ) : ℝ) ≤ r * Real.log 2 := mul_le_mul_of_nonneg_left hL1 hr0
  linarith only [h, this]

/-- **The polynomial against `2^r - 1`.** -/
theorem hcpPoly_real {c1 c2 c3 c4 c5 c6 : ℚ} (hP : HPolyOK c1 c2 c3 c4 c5 c6) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 64 + 1 / 2 ^ 20) :
    (1 / 2 ^ 12 ≤ r → |hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 r - ((2 : ℝ) ^ r - 1)| ≤
      1 / 2 ^ 50 * ((2 : ℝ) ^ r - 1)) ∧
    (|hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 r - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 59 ∨
      1 / 2 ^ 12 ≤ r) := by
  have hT := hcpT9_err hr0 (by linarith only [hr1])
  have hL0p : 0 < ((Mathri.Real.ln2Lo : ℚ) : ℝ) := by unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have hL0h : ((Mathri.Real.ln2Lo : ℚ) : ℝ) ≤ 7 / 10 := by
    unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have e : hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 r - ((2 : ℝ) ^ r - 1) =
      (hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 r - hcpT9 r) + (hcpT9 r - ((2 : ℝ) ^ r - 1)) := by ring
  constructor
  · intro hr
    have hD := hP.1 r ⟨hr, hr1⟩
    rw [e, hcpPolyD_eq]
    have hg := hcp_two_rpow_ge hr0
    set L0 := ((Mathri.Real.ln2Lo : ℚ) : ℝ)
    have h1 : |r * hcpPolyD (c1 : ℝ) c2 c3 c4 c5 c6 r| ≤ r * ((1 / 2 ^ 50 - 1 / 2 ^ 60) * L0) := by
      rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hD hr0
    have h2 : r * L0 * (1 / 2 ^ 60) ≥ 1 / 2 ^ 12 * (1 / 2) * (1 / 2 ^ 60) := by
      have : 1 / 2 ^ 12 * (1 / 2) ≤ r * L0 := by
        have : (1 : ℝ) / 2 ≤ L0 := by unfold L0 Mathri.Real.ln2Lo; push_cast; norm_num
        nlinarith only [this, hr]
      nlinarith only [this]
    have h3 : 1 / 2 ^ 50 * (r * L0) ≤ 1 / 2 ^ 50 * ((2 : ℝ) ^ r - 1) :=
      mul_le_mul_of_nonneg_left hg (by norm_num)
    have := abs_add_le (r * hcpPolyD (c1 : ℝ) c2 c3 c4 c5 c6 r) (hcpT9 r - ((2 : ℝ) ^ r - 1))
    have h4 : r * ((1 / 2 ^ 50 - 1 / 2 ^ 60) * L0) = 1 / 2 ^ 50 * (r * L0) - r * L0 * (1 / 2 ^ 60) := by
      ring
    linarith only [this, h1, hT, h2, h3, h4]
  · by_cases hr : 1 / 2 ^ 12 ≤ r
    · exact Or.inr hr
    · left
      have hB := hP.2 r ⟨hr0, by linarith only [hr]⟩
      rw [e]
      have := abs_add_le (hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 r - hcpT9 r) (hcpT9 r - ((2 : ℝ) ^ r - 1))
      have : (1 : ℝ) / 2 ^ 59 - 1 / 2 ^ 64 + 1 / 2 ^ 85 ≤ 1 / 2 ^ 59 := by norm_num
      linarith

end Mathri.Sinh
