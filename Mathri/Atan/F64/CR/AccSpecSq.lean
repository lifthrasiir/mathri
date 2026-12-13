/-
The square root of `asin`/`acos` in the accurate path, in units of `F`: with `σ = √(1 - a²)` and
`S'` within `2^-145·σ` of it,

* `arc_sq_lo`: below the word of `RN(1/√2)` (`a ≤ A0`), `σ - a ≥ 2^-54`, so `a ≤ S'`,
  `1/2 ≤ S' < 1`, and `a/S'` is within `2^-144` relative of `a/σ ∈ [a, 1]`;
* `arc_sq_hi`: from it up (`a ≥ A1`, `a ≤ 1 - 2^-53`), `a - σ ≥ 2^-54`, so `0 < S' ≤ a`, and `S'/a`
  is within `2^-144` relative of `σ/a ∈ [2^-27, 1]`.
-/
module

public import Mathri.Atan.F64.CR.AccSpecErr

@[expose] public section

namespace Mathri.Atan

/-- The square root below `RN(1/√2)`. -/
theorem arc_sq_lo {a σ S : ℝ} (ha0 : 1 / 2 ^ 55 ≤ a) (ha : a ≤ 1592262918131443 / 2 ^ 51)
    (hσ : σ = √(1 - a ^ 2)) (hS : |S - σ| ≤ σ / 2 ^ 145) :
    1 / 2 ≤ S ∧ S < 1 ∧ a ≤ S ∧ a ≤ a / σ ∧ a / σ ≤ 1 ∧ |a / S - a / σ| ≤ a / σ / 2 ^ 144 := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hσ1 : a + 1 / 2 ^ 54 ≤ σ := by
    rw [hσ]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith [ha, hapos]
  have hσ2 : 7 / 10 ≤ σ := by
    rw [hσ]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith [ha, hapos]
  have hσ3 : σ ≤ 1 - 1 / 2 ^ 111 := by
    rw [hσ, Real.sqrt_le_left (by norm_num)]
    nlinarith [ha0]
  have hσ0 : 0 < σ := by linarith only [hσ2]
  rw [abs_le] at hS
  have hS1 : 1 / 2 ≤ S := by linarith only [hS.1, hσ2]
  have hS0 : 0 < S := by linarith only [hS1]
  have haS : a ≤ S := by linarith only [hS.1, hσ1, hσ3]
  refine ⟨hS1, by linarith only [hS.2, hσ3], haS, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hσ0]; nlinarith [hσ3]
  · rw [div_le_one hσ0]; linarith only [hσ1]
  · have e : a / S - a / σ = a / σ * ((σ - S) / S) := by field_simp
    rw [e, abs_mul, abs_of_pos (div_pos hapos hσ0), div_eq_mul_one_div (a / σ) (2 ^ 144)]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hapos hσ0).le
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0, abs_le]
    constructor <;> linarith only [hS.1, hS.2, hS1, hσ3]

/-- The square root from `RN(1/√2)` up. -/
theorem arc_sq_hi {a σ S : ℝ} (ha0 : 6369051672525773 / 2 ^ 53 ≤ a) (ha : a ≤ 1 - 1 / 2 ^ 53)
    (hσ : σ = √(1 - a ^ 2)) (hS : |S - σ| ≤ σ / 2 ^ 145) :
    0 < S ∧ S ≤ a ∧ 1 / 2 ^ 27 ≤ σ / a ∧ σ / a ≤ 1 ∧ |S / a - σ / a| ≤ σ / a / 2 ^ 144 := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have hσ1 : σ ≤ a - 1 / 2 ^ 54 := by
    rw [hσ, Real.sqrt_le_left (by linarith only [ha0])]
    nlinarith [ha0, ha]
  have hσ2 : 1 / 2 ^ 27 ≤ σ := by
    rw [hσ]; refine Real.le_sqrt_of_sq_le ?_
    nlinarith [ha0, ha]
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ2
  rw [abs_le] at hS
  have hS0 : 0 < S := by linarith only [hS.1, hσ2]
  refine ⟨hS0, by linarith only [hS.2, hσ1, hσ2, ha], ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hapos]; nlinarith [hσ2, ha]
  · rw [div_le_one hapos]; linarith only [hσ1]
  · rw [← sub_div, abs_div, abs_of_pos hapos, show σ / a / 2 ^ 144 = σ / 2 ^ 144 / a by ring]
    refine div_le_div_of_nonneg_right ?_ hapos.le
    rw [abs_le]
    constructor <;> linarith only [hS.1, hS.2, hσ0]

end Mathri.Atan
