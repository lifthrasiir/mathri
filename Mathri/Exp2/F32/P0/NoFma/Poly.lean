/-
The polynomial of the short FMA-free binary32 `exp2`: `q = r·(C1 + r·C2) ≈ 2^r - 1` on
`|r| ≤ 1/127`, the range of `r` in every rounding mode (`Mathri.Exp2.F32.P0.NoFma.Red`).

* `e2nApprox`: with the coefficients within `B` of Taylor's (`e2nPolyOK`, a rational check over the
  enclosure of `log 2`), the exact polynomial is within `B + 235·2^-33` of `2^r - 1`: Taylor's
  remainder `t^3/6 + …` with `|t| = |r·log 2| ≤ 1/183`.
* `e2nPolyM_real`: its three operations in any mode add at most `2^-58`.
-/
module

public import Mathri.Exp2.F32.Kernel
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64

set_option exponentiation.threshold 2000

/-- The polynomial's coefficients against Taylor's, to `B` over `|r| ≤ 1/127`. -/
def e2nPolyOK (c1 c2 B : ℚ) : Bool :=
  decide (1 / 127 * e2D c1 1 1 + (1 / 127) ^ 2 * e2D c2 2 2 ≤ B)

private theorem e2nTerm {r : ℝ} (hr : |r| ≤ 1 / 127) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |r ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 127) ^ i * (e2D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr i) (e2D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

/-- `|t| ≤ 1/183` for `t = r·log 2`, `|r| ≤ 1/127`. -/
private theorem e2n_t {r : ℝ} (hr : |r| ≤ 1 / 127) : |r * Real.log 2| ≤ 1 / 183 := by
  obtain ⟨-, h2⟩ := Mathri.Real.ln2_mem
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ 6932 / 10000 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 6932 / 10000 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  rw [abs_mul, abs_of_pos hL0]
  calc |r| * Real.log 2 ≤ 1 / 127 * (6932 / 10000) := mul_le_mul hr hL hL0.le (by norm_num)
    _ ≤ 1 / 183 := by norm_num

/-- The exponential against its Taylor polynomial of degree 2, for `|t| ≤ 1/183`. -/
private theorem exp_taylor2 {t : ℝ} (ht : |t| ≤ 1 / 183) :
    |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ 235 / 2 ^ 33 := by
  have h := Real.exp_bound (ht.trans (by norm_num)) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h3 : |t ^ 3 / 6| ≤ (1 / 183) ^ 3 / 6 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht 3) (by norm_num)
  have h4 : |t| ^ 4 * (5 / 96) ≤ (1 / 183) ^ 4 * (5 / 96) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht 4) (by norm_num)
  have e : Real.exp t - (1 + t + t ^ 2 / 2) =
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) + t ^ 3 / 6 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : (1 / 183 : ℝ) ^ 4 * (5 / 96) + (1 / 183) ^ 3 / 6 ≤ 235 / 2 ^ 33 := by norm_num
  have h' : |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)| ≤ |t| ^ 4 * (5 / 96) := by
    convert h using 2
  linarith

/-- `|2^r - 1| ≤ 1/182` on `|r| ≤ 1/127`. -/
theorem two_rpow_sub_one_le127 {r : ℝ} (hr : |r| ≤ 1 / 127) : |(2 : ℝ) ^ r - 1| ≤ 1 / 182 := by
  have ht := e2n_t hr
  rw [Mathri.Real.two_rpow_eq]
  have hT := exp_taylor2 ht
  have h2 : (r * Real.log 2) ^ 2 / 2 ≤ (1 / 183) ^ 2 / 2 := by
    have : (r * Real.log 2) ^ 2 ≤ (1 / 183) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    linarith
  have h0 : 0 ≤ (r * Real.log 2) ^ 2 / 2 := by positivity
  have e : Real.exp (r * Real.log 2) - 1 = (Real.exp (r * Real.log 2) -
      (1 + r * Real.log 2 + (r * Real.log 2) ^ 2 / 2)) + (r * Real.log 2 +
      (r * Real.log 2) ^ 2 / 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : |r * Real.log 2 + (r * Real.log 2) ^ 2 / 2| ≤ 1 / 183 + (1 / 183) ^ 2 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h0]; linarith
  have : (235 : ℝ) / 2 ^ 33 + (1 / 183 + (1 / 183) ^ 2 / 2) ≤ 1 / 182 := by norm_num
  linarith

/-- **The approximation** on `|r| ≤ 1/127`, from the obligation `e2nPolyOK c1 c2 B`. -/
theorem e2nApprox {c1 c2 B : ℚ} (h : e2nPolyOK c1 c2 B = true) {r : ℝ} (hr : |r| ≤ 1 / 127) :
    |r * c1 + r ^ 2 * c2 - ((2 : ℝ) ^ r - 1)| ≤ (B : ℝ) + 235 / 2 ^ 33 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have hob : |r * ((c1 : ℝ) - Real.log 2) + r ^ 2 * ((c2 : ℝ) - Real.log 2 ^ 2 / 2)| ≤ (B : ℝ) := by
    have hL' : Real.log 2 ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi := ⟨h1, h2⟩
    unfold e2nPolyOK at h
    have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
    push_cast at h'
    have t1 := e2nTerm hr c1 1 1 (by norm_num) hL'
    have t2 := e2nTerm hr c2 2 2 (by norm_num) hL'
    simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2
    have := abs_add_le (r * ((c1 : ℝ) - Real.log 2)) (r ^ 2 * ((c2 : ℝ) - Real.log 2 ^ 2 / 2))
    linarith
  have hT := exp_taylor2 (e2n_t hr)
  rw [Mathri.Real.two_rpow_eq]
  have e : r * (c1 : ℝ) + r ^ 2 * c2 - (Real.exp (r * Real.log 2) - 1) =
      (r * ((c1 : ℝ) - Real.log 2) + r ^ 2 * ((c2 : ℝ) - Real.log 2 ^ 2 / 2)) -
      (Real.exp (r * Real.log 2) - (1 + r * Real.log 2 + (r * Real.log 2) ^ 2 / 2)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- A product `m ≈ r·a` with `a` within `e` of `A`. -/
private theorem horner_mul {U H r a A m R e B : ℝ} (hU : 0 ≤ U) (hr : |r| ≤ R) (ha : |a - A| ≤ e)
    (hA : |A| ≤ B) (hm : |m - r * a| ≤ U * |r * a| + H) :
    |m - r * A| ≤ R * e + U * (R * (B + e)) + H := by
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have h1 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr ha (abs_nonneg _) hR
  have h2 : |r * a| ≤ R * (B + e) := by
    rw [abs_mul]
    have : |a| ≤ B + e := by
      have := abs_sub_abs_le_abs_sub a A; linarith only [this, ha, hA]
    exact mul_le_mul hr this (abs_nonneg _) hR
  have h3 : U * |r * a| ≤ U * (R * (B + e)) := mul_le_mul_of_nonneg_left h2 hU
  have e' : m - r * A = (m - r * a) + (r * a - r * A) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [hm, h1, h3]

/-- The rounding error of the polynomial in any mode, on `|r| ≤ 1/127`. -/
theorem e2nPolyM_real {r c1 c2 m2 a1 q : ℝ}
    (hr : |r| ≤ 1 / 127) (hc1 : |c1| ≤ 7 / 10) (hc2 : |c2| ≤ 1 / 4)
    (em2 : |m2 - r * c2| ≤ 2 * u * |r * c2| + 2 * η)
    (ea1 : |a1 - (c1 + m2)| ≤ 2 * u * |c1 + m2| + 2 * η)
    (eq : |q - r * a1| ≤ 2 * u * |r * a1| + 2 * η) :
    |q - (r * c1 + r ^ 2 * c2)| ≤ 1 / 2 ^ 58 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
  rw [hu] at em2 ea1 eq
  have hU' : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  have b2 : |r * c2| ≤ 1 / 127 * (1 / 4) := pm hr hc2
  have b1 : |c1 + r * c2| ≤ 7 / 10 + 1 / 127 * (1 / 4) :=
    (abs_add_le _ _).trans (by linarith only [hc1, b2])
  -- m2, a1 against `r·c2`, `c1 + r·c2`
  have s2 : |m2 - r * c2| ≤ 1 / 2 ^ 52 * (1 / 127 * (1 / 4)) + 2 * η := by
    have := mul_le_mul_of_nonneg_left b2 hU'; linarith only [em2, this]
  have s1 : |a1 - (c1 + r * c2)| ≤ 1 / 2 ^ 52 * (1 / 127 * (1 / 4)) + 2 * η +
      1 / 2 ^ 52 * (7 / 10 + 1 / 127 * (1 / 4) + (1 / 2 ^ 52 * (1 / 127 * (1 / 4)) + 2 * η)) +
      2 * η := by
    have h2 : |c1 + m2| ≤ 7 / 10 + 1 / 127 * (1 / 4) + (1 / 2 ^ 52 * (1 / 127 * (1 / 4)) + 2 * η) := by
      have e : c1 + m2 = (c1 + r * c2) + (m2 - r * c2) := by ring
      rw [e]; exact (abs_add_le _ _).trans (by linarith only [b1, s2])
    have h3 := mul_le_mul_of_nonneg_left h2 hU'
    have e : a1 - (c1 + r * c2) = (a1 - (c1 + m2)) + (m2 - r * c2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ea1, s2, h3]
  have s0 := horner_mul hU' hr s1 b1 eq
  have e : r * c1 + r ^ 2 * c2 = r * (c1 + r * c2) := by ring
  rw [e]
  refine s0.trans ?_
  generalize 2 * η = H at hH hη0 ⊢
  norm_num
  linarith only [hH, hη0]

end Mathri.Exp2
