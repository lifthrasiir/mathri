/-
`V` of the accurate path of the binary64 `log1p_cr` (`Mathri.Log1p.lpV`) on the word `w` of `x`
(`lpV_range`, `lpV_log`): for `997 ≤ E ≤ 2046` (`|x| ≥ 2^-26`), `2^376 + 2^350 ≤ V < 2^381`, and
`log2 (V/2^376) + K` is `log2(1 + a)` exactly up to `K = 376`, and within `2^-144·log2(1 + a)`
beyond, `a = M·2^(E - 1075)`.
-/
module

public import Mathri.Log1p.F64.CR.Acc
import Mathri.Real.Log2
import Mathri.Atan.F64.CR.LinDec

@[expose] public section

namespace Mathri.Log1p

open Mathri.Atan

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The range of `V`, and `K`. -/
theorem lpV_range (w : ℕ) (hE0 : 997 ≤ arcE w) (hE1 : arcE w ≤ 2046) :
    2 ^ 376 + 2 ^ 350 ≤ lpV w ∧ lpV w < 2 ^ 381 ∧ lpK w ≤ 1022 ∧
      (arcE w ≤ 1024 → lpK w = 0) := by
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hM2 : arcM w < 2 ^ 53 := arcM_lt w
  have hK : lpK w = arcE w - min (arcE w) 1024 := rfl
  have hV : lpV w = lpP w + arcM w * 2 ^ (min (arcE w) 1024 - 699) := rfl
  refine ⟨?_, ?_, by omega, fun h => by omega⟩
  · by_cases h0 : lpK w = 0
    · have hP : lpP w = 2 ^ 376 := by unfold lpP; rw [h0]; rfl
      rw [hV, hP]
      have : 2 ^ 350 ≤ arcM w * 2 ^ (min (arcE w) 1024 - 699) :=
        calc 2 ^ 350 = 2 ^ 52 * 2 ^ 298 := by norm_num
          _ ≤ _ := Nat.mul_le_mul hM1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · rw [hV, show min (arcE w) 1024 = 1024 by omega]
      have : 2 ^ 377 ≤ arcM w * 2 ^ (1024 - 699) :=
        calc 2 ^ 377 = 2 ^ 52 * 2 ^ 325 := by norm_num
          _ ≤ _ := Nat.mul_le_mul hM1 le_rfl
      omega
  · have hP : lpP w ≤ 2 ^ 376 := by
      unfold lpP; split_ifs
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact Nat.zero_le _
    have : arcM w * 2 ^ (min (arcE w) 1024 - 699) < 2 ^ 378 :=
      calc arcM w * 2 ^ (min (arcE w) 1024 - 699) < 2 ^ 53 * 2 ^ 325 :=
            Nat.mul_lt_mul_of_lt_of_le hM2 (Nat.pow_le_pow_right (by norm_num) (by omega))
              (by positivity)
        _ = 2 ^ 378 := by norm_num
    rw [hV]; omega

/-- **`log2 (V/2^376) + K` against `log2(1 + a)`.** -/
theorem lpV_log (w : ℕ) (hE0 : 997 ≤ arcE w) (hE1 : arcE w ≤ 2046) :
    |Real.logb 2 ((lpV w : ℝ) / 2 ^ 376) + (lpK w : ℝ) -
        Real.logb 2 (1 + (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075))| ≤
      Real.logb 2 (1 + (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075)) / 2 ^ 144 := by
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  set E := arcE w with hEd
  set M := arcM w with hMd
  set K := lpK w with hKd
  have hK : K = E - min E 1024 := rfl
  have hM0 : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  set a : ℝ := (M : ℝ) * 2 ^ ((E : ℤ) - 1075) with had
  have ha0 : 0 < a := by positivity
  have hV : (lpV w : ℝ) = (lpP w : ℝ) + M * 2 ^ (min E 1024 - 699) := by
    rw [show lpV w = lpP w + M * 2 ^ (min E 1024 - 699) from rfl]; push_cast; ring
  have hl0 : 0 ≤ Real.logb 2 (1 + a) := Real.logb_nonneg (by norm_num) (by linarith only [ha0])
  by_cases hK3 : K ≤ 376
  · have hP : (lpP w : ℝ) = 2 ^ (376 - K) := by
      unfold lpP; rw [← hKd, ite_eq_left_of_eq_true _ _ (eq_true hK3)]; push_cast; rfl
    have e : (lpV w : ℝ) / 2 ^ 376 = (1 + a) / 2 ^ K := by
      rw [hV, hP, had]
      have e1 : (2 : ℝ) ^ (376 - K) * 2 ^ K = 2 ^ 376 := by rw [← pow_add]; congr 1; omega
      have e2 : (2 : ℝ) ^ (min E 1024 - 699) * 2 ^ K = 2 ^ ((E : ℤ) - 1075) * 2 ^ 376 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
          ← zpow_add₀ (by norm_num)]
        congr 1; push_cast [show 699 ≤ min E 1024 by omega, show K = E - min E 1024 from hK,
          show min E 1024 ≤ E from min_le_left _ _]; ring
      field_simp
      linear_combination (M : ℝ) * e2 + e1
    rw [e, Real.logb_div (by linarith only [ha0]) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    rw [show Real.logb 2 (1 + a) - (K : ℝ) * 1 + (K : ℝ) - Real.logb 2 (1 + a) = 0 by ring,
      abs_zero]
    positivity
  · have hP : (lpP w : ℝ) = 0 := by unfold lpP; rw [← hKd, ite_eq_right_of_eq_false _ _ (eq_false hK3)]; simp
    have hmE : min E 1024 = 1024 := by omega
    have hEK : (E : ℤ) = 1024 + K := by push_cast [hK, hmE]; omega
    have e : (lpV w : ℝ) / 2 ^ 376 = a / 2 ^ K := by
      rw [hV, hP, had, hmE, hEK]
      have e2 : (2 : ℝ) ^ (1024 - 699) * 2 ^ K = 2 ^ ((1024 + (K : ℤ)) - 1075) * 2 ^ 376 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
          ← zpow_add₀ (by norm_num)]
        congr 1; push_cast; ring
      field_simp
      linear_combination (M : ℝ) * e2
    rw [e, Real.logb_div ha0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    rw [show Real.logb 2 a - (K : ℝ) * 1 + (K : ℝ) - Real.logb 2 (1 + a) =
      -(Real.logb 2 (1 + a) - Real.logb 2 a) by ring, abs_neg]
    -- `a ≥ 2^378`
    have ha378 : (2 : ℝ) ^ 378 ≤ a := by
      rw [had, hEK]
      have k : (2 : ℝ) ^ 378 ≤ 2 ^ 52 * 2 ^ ((1024 + (K : ℤ)) - 1075) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      exact k.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hM1) (by positivity))
    have hd : Real.logb 2 (1 + a) - Real.logb 2 a = Real.logb 2 (1 + 1 / a) := by
      rw [← Real.logb_div (by linarith only [ha0]) ha0.ne']; congr 1; field_simp; ring
    have hd0 : 0 ≤ Real.logb 2 (1 + 1 / a) := Real.logb_nonneg (by norm_num) (by
      have : 0 < 1 / a := by positivity
      linarith only [this])
    rw [hd, abs_of_nonneg hd0]
    have hia : 1 / a ≤ 1 / 2 ^ 378 := one_div_le_one_div_of_le (by positivity) ha378
    have hb := Mathri.Real.abs_logb2_one_add_le (w := 1 / a) (by
      rw [abs_of_pos (by positivity)]; exact hia.trans (by norm_num))
    rw [abs_of_nonneg hd0, abs_of_pos (by positivity)] at hb
    have hla : 378 ≤ Real.logb 2 (1 + a) := by
      have : Real.logb 2 ((2 : ℝ) ^ 378) ≤ Real.logb 2 (1 + a) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [ha378])
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      -- (cast)
    have : 1449 / 1000 * (1 / a) ≤ 378 / 2 ^ 144 := by
      have := mul_le_mul_of_nonneg_left hia (by norm_num : (0 : ℝ) ≤ 1449 / 1000)
      exact this.trans (by norm_num)
    have k2 : (378 : ℝ) / 2 ^ 144 ≤ Real.logb 2 (1 + a) / 2 ^ 144 :=
      div_le_div_of_nonneg_right hla (by norm_num)
    linarith only [hb, this, k2]

end Mathri.Log1p
