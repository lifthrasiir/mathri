/-
The polynomials of the binary32 `exp10m1` kernel against the functions they approximate.

* `expPoly_real`: a polynomial `P` within `ε` of the Taylor polynomial of `(e^(zL₀) - 1)/z` of
  degree `N - 1` on `|z| ≤ R` gives `|z·P - (e^(zL) - 1)| ≤ (ε + 4δ + ρ)·|z|`, for `|L - L₀| ≤ δ`
  and the Taylor remainder `ρ`.
* `SPolyOK`, `QPolyOK`: the comparisons with the Taylor polynomials, for `S ≈ (10^z - 1)/z` on
  `|z| ≤ 1/64` and `Q ≈ (2^r - 1)/r` on `|r| ≤ 1/63`, which FloatLib's `interval` decides for an
  instance (`Mathri.Exp10m1.F32.Cert`). `sPoly_real`, `qPoly_real`: their consequences.
-/
module

public import Mathri.Exp10m1.Horner
public import Mathri.Exp10m1.Real

@[expose] public section

namespace Mathri.Exp10m1

open Finset

set_option exponentiation.threshold 2000

/-- The Taylor polynomial of `(e^(zL) - 1)/z` of degree `N - 1`. -/
noncomputable def expT (N : ℕ) (L z : ℝ) : ℝ :=
  ∑ m ∈ range N, L ^ (m + 1) * z ^ m / ((m + 1).factorial : ℝ)

/-- The coefficient of the Taylor remainder of `exp` after `n` terms (`Real.exp_bound`). -/
noncomputable def expRemC (n : ℕ) : ℝ := (n.succ : ℝ) / ((n.factorial : ℝ) * n)

theorem expRemC_nonneg (n : ℕ) : 0 ≤ expRemC n := by unfold expRemC; positivity

/-- **A polynomial against `e^(zL) - 1`.** -/
theorem expPoly_real {L L0 z P R δ ε : ℝ} (N : ℕ) (hz : |z| ≤ R) (hL0 : 0 < L0)
    (hRL : R * L0 ≤ 1 / 2) (hR1 : R * δ ≤ 1 / 4) (hδ : |L - L0| ≤ δ)
    (hP : |P - expT N L0 z| ≤ ε) :
    |z * P - (Real.exp (z * L) - 1)| ≤
      (ε + 4 * δ + (R * L0) ^ N * L0 * expRemC (N + 1)) * |z| := by
  have hR0 : 0 ≤ R := (abs_nonneg z).trans hz
  set t := z * L0 with ht
  have hta : |t| ≤ R * L0 := by
    rw [ht, abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_right hz hL0.le
  have hT := Real.exp_bound (x := t) (hta.trans (by linarith only [hRL])) (n := N + 1) (by omega)
  have hsum : ∑ m ∈ range (N + 1), t ^ m / (m.factorial : ℝ) = 1 + z * expT N L0 z := by
    simp only [sum_range_succ', expT, mul_sum, ht, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [hsum] at hT
  have hT' : |Real.exp t - (1 + z * expT N L0 z)| ≤ |t| ^ (N + 1) * expRemC (N + 1) := hT
  have hc0 := expRemC_nonneg (N + 1)
  have hrem : |t| ^ (N + 1) ≤ |z| * ((R * L0) ^ N * L0) := by
    rw [ht, abs_mul, abs_of_pos hL0, mul_pow, pow_succ, pow_succ]
    have h1 : |z| ^ N * L0 ^ N ≤ (R * L0) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hz hL0.le) N
    have h2 : 0 ≤ |z| * L0 := by positivity
    nlinarith [abs_nonneg z]
  -- e^(zL) against e^(zL0)
  have hd : |z * (L - L0)| ≤ 1 / 4 := by
    rw [abs_mul]
    calc |z| * |L - L0| ≤ R * δ := mul_le_mul hz hδ (abs_nonneg _) hR0
      _ ≤ 1 / 4 := hR1
  have he1 := Real.abs_exp_sub_one_le (x := z * (L - L0)) (hd.trans (by norm_num))
  have het : Real.exp t ≤ 2 := by
    have := Real.exp_le_exp.2 (show t ≤ 1 / 2 by linarith only [(abs_le.1 hta).2, hRL])
    exact this.trans (by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)])
  have hexp : Real.exp (z * L) = Real.exp t * Real.exp (z * (L - L0)) := by
    rw [← Real.exp_add, ht]; ring_nf
  have hdiff : |Real.exp (z * L) - Real.exp t| ≤ 4 * δ * |z| := by
    rw [hexp, show Real.exp t * Real.exp (z * (L - L0)) - Real.exp t =
      Real.exp t * (Real.exp (z * (L - L0)) - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos t)]
    have h3 : 2 * |z * (L - L0)| ≤ 2 * (δ * |z|) := by
      have := mul_le_mul_of_nonneg_right hδ (abs_nonneg z)
      rw [abs_mul, mul_comm]; linarith only [this]
    calc Real.exp t * |Real.exp (z * (L - L0)) - 1| ≤ 2 * (2 * (δ * |z|)) :=
          mul_le_mul het (he1.trans h3) (abs_nonneg _) (by norm_num)
      _ = 4 * δ * |z| := by ring
  have hPz : |z * P - z * expT N L0 z| ≤ ε * |z| := by
    rw [← mul_sub, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hP (abs_nonneg _)
  have e : z * P - (Real.exp (z * L) - 1) = (z * P - z * expT N L0 z) +
      ((1 + z * expT N L0 z) - Real.exp t) + (Real.exp t - Real.exp (z * L)) := by ring
  rw [e]
  have a1 := abs_add_le ((z * P - z * expT N L0 z) + ((1 + z * expT N L0 z) - Real.exp t))
    (Real.exp t - Real.exp (z * L))
  have a2 := abs_add_le (z * P - z * expT N L0 z) ((1 + z * expT N L0 z) - Real.exp t)
  have b2 : |(1 + z * expT N L0 z) - Real.exp t| ≤
      |z| * ((R * L0) ^ N * L0) * expRemC (N + 1) := by
    rw [abs_sub_comm]
    exact hT'.trans (mul_le_mul_of_nonneg_right hrem hc0)
  rw [abs_sub_comm] at hdiff
  have : |z| * ((R * L0) ^ N * L0) * expRemC (N + 1) =
      (R * L0) ^ N * L0 * expRemC (N + 1) * |z| := by ring
  have e2 : (ε + 4 * δ + (R * L0) ^ N * L0 * expRemC (N + 1)) * |z| =
      ε * |z| + 4 * δ * |z| + (R * L0) ^ N * L0 * expRemC (N + 1) * |z| := by ring
  rw [e2]
  linarith [a1, a2, b2, hdiff, hPz, this]

/-- `lh + S` within `ε` of the Taylor polynomial of `(10^z - 1)/z` (degree 11, `log 10` from
below) on `|z| ≤ 1/64`. -/
def SPolyOK (lh : ℚ) (cS : List ℚ) (ε : ℚ) : Prop :=
  ∀ z ∈ Set.Icc (-(1 / 64 : ℝ)) (1 / 64), |(lh + hornerR z cS) - expT 12 (ln10Lo : ℝ) z| ≤ ε

/-- `Q` within `ε` of the Taylor polynomial of `(2^r - 1)/r` (degree 9, `log 2` from below) on
`|r| ≤ 1/63`. -/
def QPolyOK (cQ : List ℚ) (ε : ℚ) : Prop :=
  ∀ r ∈ Set.Icc (-(1 / 63 : ℝ)) (1 / 63),
    |hornerR r cQ - expT 10 (Mathri.Real.ln2Lo : ℝ) r| ≤ ε

/-- **`S` against `10^z - 1`.** -/
theorem sPoly_real {lh : ℚ} {cS : List ℚ} {ε : ℚ} (h : SPolyOK lh cS ε) {z : ℝ}
    (hz : |z| ≤ 1 / 64) :
    |z * (lh + hornerR z cS) - ((10 : ℝ) ^ z - 1)| ≤ (ε + 1 / 2 ^ 80) * |z| := by
  obtain ⟨l1, l2⟩ := ln10_mem
  have hL0 : (0 : ℝ) < (ln10Lo : ℝ) := by unfold ln10Lo l10N l54N Mathri.Real.ln2N256; norm_num
  have hLh : (ln10Lo : ℝ) ≤ 2302586 / 1000000 := by
    unfold ln10Lo l10N l54N Mathri.Real.ln2N256; norm_num
  have hδ : |Real.log 10 - ln10Lo| ≤ 1 / 2 ^ 253 := by
    have : (ln10Hi : ℝ) - ln10Lo = 8 / 2 ^ 256 := by unfold ln10Hi ln10Lo; push_cast; ring
    rw [abs_of_nonneg (by linarith only [l1])]; linarith only [l2, this]
  have hza := abs_le.1 hz
  have := expPoly_real (L := Real.log 10) (L0 := ln10Lo) (z := z) (P := lh + hornerR z cS)
    (R := 1 / 64) (δ := 1 / 2 ^ 253) (ε := ε) 12 hz hL0 (by linarith only [hLh]) (by norm_num) hδ
    (h z ⟨hza.1, hza.2⟩)
  rw [rpow10_eq]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hc : (1 / 64 * (ln10Lo : ℝ)) ^ 12 * ln10Lo * expRemC (12 + 1) ≤ 1 / 2 ^ 82 := by
    have h1 : (1 / 64 * (ln10Lo : ℝ)) ^ 12 ≤ (1 / 64 * (2302586 / 1000000)) ^ 12 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hLh]) 12
    have h2 : expRemC (12 + 1) = 14 / (6227020800 * 13) := by
      unfold expRemC; simp [Nat.factorial]
    rw [h2]
    have h3 : (1 / 64 * (2302586 / 1000000 : ℝ)) ^ 12 * (2302586 / 1000000) *
        (14 / (6227020800 * 13)) ≤ 1 / 2 ^ 82 := by norm_num
    have h4 : (1 / 64 * (ln10Lo : ℝ)) ^ 12 * ln10Lo ≤
        (1 / 64 * (2302586 / 1000000 : ℝ)) ^ 12 * (2302586 / 1000000) :=
      mul_le_mul h1 hLh hL0.le (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 14 / (6227020800 * 13))
    linarith only [h5, h3]
  have : (4 : ℝ) * (1 / 2 ^ 253) + 1 / 2 ^ 82 ≤ 1 / 2 ^ 80 := by norm_num
  linarith only [hc, this]

/-- **`Q` against `2^r - 1`.** -/
theorem qPoly_real {cQ : List ℚ} {ε : ℚ} (h : QPolyOK cQ ε) {r : ℝ} (hr : |r| ≤ 1 / 63) :
    |r * hornerR r cQ - ((2 : ℝ) ^ r - 1)| ≤ (ε + 1 / 2 ^ 80) * |r| := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hL0 : (0 : ℝ) < (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
  have hLh : (Mathri.Real.ln2Lo : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Lo; norm_num
  have hδ : |Real.log 2 - Mathri.Real.ln2Lo| ≤ 1 / 2 ^ 127 := by
    have : (Mathri.Real.ln2Hi : ℝ) - Mathri.Real.ln2Lo = 1 / 2 ^ 127 := by
      unfold Mathri.Real.ln2Hi Mathri.Real.ln2Lo; push_cast; norm_num
    rw [abs_of_nonneg (by linarith only [l1])]; linarith only [l2, this]
  have hra := abs_le.1 hr
  have := expPoly_real (L := Real.log 2) (L0 := Mathri.Real.ln2Lo) (z := r) (P := hornerR r cQ)
    (R := 1 / 63) (δ := 1 / 2 ^ 127) (ε := ε) 10 hr hL0 (by linarith only [hLh]) (by norm_num) hδ
    (h r ⟨hra.1, hra.2⟩)
  rw [Mathri.Real.two_rpow_eq]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have h2 : expRemC (10 + 1) = 12 / (39916800 * 11) := by
    unfold expRemC; simp [Nat.factorial]
  rw [h2]
  have h1 : (1 / 63 * (Mathri.Real.ln2Lo : ℝ)) ^ 10 ≤ (1 / 63 * (7 / 10)) ^ 10 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hLh]) 10
  have h4 : (1 / 63 * (Mathri.Real.ln2Lo : ℝ)) ^ 10 * Mathri.Real.ln2Lo ≤
      (1 / 63 * (7 / 10 : ℝ)) ^ 10 * (7 / 10) := mul_le_mul h1 hLh hL0.le (by positivity)
  have h3 : (1 / 63 * (7 / 10 : ℝ)) ^ 10 * (7 / 10) * (12 / (39916800 * 11)) ≤ 1 / 2 ^ 82 := by
    norm_num
  have : (4 : ℝ) * (1 / 2 ^ 127) + 1 / 2 ^ 82 ≤ 1 / 2 ^ 80 := by norm_num
  have h5 := mul_le_mul_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 12 / (39916800 * 11))
  linarith only [h5, h3, this]

end Mathri.Exp10m1
