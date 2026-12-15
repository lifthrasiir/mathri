/-
The reduction of `mathri_atanf_cr` (`Mathri.Atan.F32.CR.CellPoly.Fn`) in the reals.

For `1 ≤ i ≤ 192` the argument `a` and the centre `c = C[i]` are multiples of `P = 2^(E-155)`
(`E` the exponent field of `a`): `a = 32·A·P`, `c = M·P` with `2^28 ≤ 32A, M < 2^29` and
`32A - M` odd, at most `2^23 + 1` in magnitude. Then `h = (a - c)/(1 + a·c)` is nonzero, at most
`1/64 + 2^-29` and at most `arctan a / 15` in magnitude (`acp_mid_real`).

In any rounding mode the computed `h` (`1 + a·c` and the quotient rounded, `a - c` and `a·c`
exact) is within `δ = 2^-51 + 2^-100` of `h` relatively (`acp_div_real`); for `a ≥ 64`, where
`h = -1/a`, likewise.
-/
module

public import Mathri.F64.Ops
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 _root_.Real

set_option exponentiation.threshold 2000

/-- The relative error of the computed `h`. -/
noncomputable abbrev acpδ : ℝ := 1 / 2 ^ 51 + 1 / 2 ^ 100

/-- **The reduced argument of an entry `1 ≤ i ≤ 192`.** -/
theorem acp_mid_real {P a c : ℝ} (hP0 : 1 / 2 ^ 34 ≤ P) (hP1 : P ≤ 1 / 2 ^ 23)
    (ha0 : 2 ^ 28 * P ≤ a) (ha1 : a ≤ 2 ^ 29 * P) (hc0 : 2 ^ 28 * P ≤ c) (hc1 : c ≤ 2 ^ 29 * P)
    (hd0 : P ≤ |a - c|) (hd1 : |a - c| ≤ (2 ^ 23 + 1) * P) :
    0 < 1 + a * c ∧ |(a - c) / (1 + a * c)| ≤ 1 / 64 + 1 / 2 ^ 29 ∧
      |(a - c) / (1 + a * c)| ≤ arctan a / 15 ∧ 1 / 2 ^ 47 ≤ |(a - c) / (1 + a * c)| := by
  have hPp : 0 < P := lt_of_lt_of_le (by norm_num) hP0
  have hap : 0 < a := lt_of_lt_of_le (by positivity) ha0
  have hcp : 0 < c := lt_of_lt_of_le (by positivity) hc0
  have hac0 : 0 ≤ a * c := by positivity
  have hD : 0 < 1 + a * c := by linarith only [hac0]
  rw [abs_div, abs_of_pos hD]
  refine ⟨hD, ?_, ?_, ?_⟩
  · -- `1 + a·c ≥ 1 + (2^28 P)^2 ≥ 2·2^28 P`
    have h1 : (2 ^ 28 * P) * (2 ^ 28 * P) ≤ a * c := mul_le_mul ha0 hc0 (by positivity) hap.le
    have h2 : 2 * (2 ^ 28 * P) ≤ 1 + (2 ^ 28 * P) * (2 ^ 28 * P) := by
      nlinarith only [sq_nonneg (2 ^ 28 * P - 1)]
    rw [div_le_iff₀ hD]
    have h3 : (2 ^ 23 + 1) * P ≤ (1 / 64 + 1 / 2 ^ 29) * (2 * (2 ^ 28 * P)) := by
      have : (1 / 64 + 1 / 2 ^ 29 : ℝ) * (2 * 2 ^ 28) = 2 ^ 23 + 1 := by norm_num
      nlinarith only [this, hPp]
    have h4 : (1 / 64 + 1 / 2 ^ 29) * (2 * (2 ^ 28 * P)) ≤ (1 / 64 + 1 / 2 ^ 29) * (1 + a * c) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by norm_num)
    linarith only [hd1, h3, h4]
  · -- `|a - c|·(1 + a²) ≤ 2·|a - c|·(1 + a·c)` and `2|a - c| ≤ a/15`
    have hat := Mathri.Real.div_one_add_sq_le_arctan hap.le
    have hA : 0 < 1 + a ^ 2 := by positivity
    have h1 : a ^ 2 ≤ 2 * (a * c) := by
      have : a ≤ 2 * c := by linarith only [ha1, hc0]
      nlinarith only [this, hap]
    have h2 : 2 * |a - c| ≤ a / 15 := by
      have : 2 * ((2 ^ 23 + 1) * P) ≤ 2 ^ 28 * P / 15 := by nlinarith only [hPp]
      linarith only [hd1, this, ha0]
    have h3 : |a - c| / (1 + a * c) ≤ (a / 15) / (1 + a ^ 2) := by
      rw [div_le_div_iff₀ hD hA]
      have : |a - c| * (1 + a ^ 2) ≤ |a - c| * (2 * (1 + a * c)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1]) (abs_nonneg _)
      nlinarith only [this, h2, hD]
    have h4 : (a / 15) / (1 + a ^ 2) = (a / (1 + a ^ 2)) / 15 := by ring
    rw [h4] at h3
    linarith only [h3, hat]
  · -- `1 + a·c ≤ 1 + 2^58 P^2 ≤ 2^13`
    have h1 : a * c ≤ (2 ^ 29 * P) * (2 ^ 29 * P) := mul_le_mul ha1 hc1 hcp.le (by positivity)
    have h2 : (2 ^ 29 * P) * (2 ^ 29 * P) ≤ 2 ^ 12 := by
      have : 2 ^ 29 * P ≤ 2 ^ 6 := by
        have := mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 2 ^ 29)
        linarith only [this, show (2 : ℝ) ^ 29 * (1 / 2 ^ 23) = 2 ^ 6 by norm_num]
      nlinarith only [this, hPp]
    rw [le_div_iff₀ hD]
    have : 1 / 2 ^ 47 * (1 + a * c) ≤ 1 / 2 ^ 47 * 2 ^ 13 :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by norm_num)
    have e : (1 : ℝ) / 2 ^ 47 * 2 ^ 13 = 1 / 2 ^ 34 := by norm_num
    linarith only [this, e, hP0, hd0]

/-- **The rounded quotient** `h ≈ n/d`, `d ≈ D = 1 + a·c`: within `δ` of `n/D` relatively. -/
theorem acp_div_real {n D d h : ℝ} (hD : 1 ≤ D) (hd : |d - D| ≤ 1 / 2 ^ 52 * D)
    (hh : |h - n / d| ≤ 1 / 2 ^ 52 * |n / d| + 2 * η) (hlo : 1 / 2 ^ 47 ≤ |n / D|) :
    |h - n / D| ≤ acpδ * |n / D| := by
  obtain ⟨x, hx⟩ : ∃ x, x = n / D := ⟨_, rfl⟩
  rw [← hx] at hlo ⊢
  have hDp : 0 < D := by linarith only [hD]
  have hd0 : (1 - 1 / 2 ^ 52) * D ≤ d := by
    have := (abs_le.1 hd).1; linarith only [this]
  have hdp : 0 < d := lt_of_lt_of_le (by nlinarith only [hDp]) hd0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / 2 ^ 52 * (1 + 1 / 2 ^ 51) := ⟨_, rfl⟩
  have e : n / d - x = x * (D - d) / d := by rw [hx]; field_simp
  have hq : |n / d - x| ≤ K * |x| := by
    rw [e, abs_div, abs_mul, abs_of_pos hdp, div_le_iff₀ hdp]
    have h1 : |D - d| ≤ 1 / 2 ^ 52 * D := by rw [abs_sub_comm]; exact hd
    have h2 : |x| * |D - d| ≤ |x| * (1 / 2 ^ 52 * D) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : 1 / 2 ^ 52 * D ≤ K * d := by
      have hk : (1 : ℝ) / 2 ^ 52 ≤ K * (1 - 1 / 2 ^ 52) := by rw [hK]; norm_num
      have hK0 : 0 ≤ K := by rw [hK]; norm_num
      have := mul_le_mul_of_nonneg_left hd0 hK0
      nlinarith only [hk, this, hDp]
    have h4 : |x| * (1 / 2 ^ 52 * D) ≤ |x| * (K * d) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    linarith only [h2, h4]
  have hnd : |n / d| ≤ (1 + K) * |x| := by
    have := abs_sub_abs_le_abs_sub (n / d) x
    linarith only [this, hq]
  have hη : 2 * η ≤ 1 / 2 ^ 1000 * |x| := by
    have : 2 * η = 1 / 2 ^ 1074 := by norm_num [η]
    rw [this]
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1000 * (1 / 2 ^ 47) := by norm_num
    have := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    linarith only [h2, this]
  have h5 := abs_sub_le h (n / d) x
  have h6 : 1 / 2 ^ 52 * |n / d| ≤ 1 / 2 ^ 52 * ((1 + K) * |x|) :=
    mul_le_mul_of_nonneg_left hnd (by norm_num)
  have h7 : 1 / 2 ^ 52 * ((1 + K) * |x|) + K * |x| + 1 / 2 ^ 1000 * |x| ≤ acpδ * |x| := by
    have : 1 / 2 ^ 52 * (1 + K) + K + 1 / 2 ^ 1000 ≤ acpδ := by rw [hK]; norm_num
    nlinarith only [this, abs_nonneg x]
  calc |h - x| ≤ |h - n / d| + |n / d - x| := h5
    _ ≤ (1 / 2 ^ 52 * |n / d| + 2 * η) + K * |x| := add_le_add hh hq
    _ ≤ (1 / 2 ^ 52 * ((1 + K) * |x|) + 1 / 2 ^ 1000 * |x|) + K * |x| :=
        add_le_add (add_le_add h6 hη) le_rfl
    _ = 1 / 2 ^ 52 * ((1 + K) * |x|) + K * |x| + 1 / 2 ^ 1000 * |x| := by ring
    _ ≤ acpδ * |x| := h7

/-- **The rounded quotient** `h ≈ -1/a` for `a ≥ 64`: within `δ` of `-1/a` relatively. -/
theorem acp_inv_real {a h : ℝ} (ha : 64 ≤ a) (ha1 : a ≤ 2 ^ 128)
    (hh : |h - -1 / a| ≤ 1 / 2 ^ 52 * |-1 / a| + 2 * η) :
    |h - -1 / a| ≤ acpδ * |-1 / a| ∧ 1 / 2 ^ 128 ≤ |-1 / a| ∧ |-1 / a| ≤ 1 / 64 := by
  have hap : 0 < a := by linarith only [ha]
  have e : |-1 / a| = 1 / a := by rw [abs_div, abs_neg, abs_one, abs_of_pos hap]
  rw [e] at hh ⊢
  have hlo : 1 / 2 ^ 128 ≤ 1 / a := one_div_le_one_div_of_le hap ha1
  refine ⟨?_, hlo, one_div_le_one_div_of_le (by norm_num) ha⟩
  have hη : 2 * η ≤ 1 / 2 ^ 900 * (1 / a) := by
    have : 2 * η = 1 / 2 ^ 1074 := by norm_num [η]
    rw [this]
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 128) := by norm_num
    have := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 900)
    linarith only [h2, this]
  have : 1 / 2 ^ 52 * (1 / a) + 1 / 2 ^ 900 * (1 / a) ≤ acpδ * (1 / a) := by
    have h0 : 0 ≤ 1 / a := by positivity
    have : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 900 ≤ acpδ := by norm_num
    nlinarith only [this, h0]
  linarith only [hh, hη, this]

end Mathri.Atan
