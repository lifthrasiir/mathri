/-
The last step of the binary64 `softmax2`: a rounded quotient times a power of two, faithful in the
subnormal range too (`scale_round`).
-/
module

public import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Softmax2.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **A rounded quotient times `2^k`**, rounded again where it is subnormal, is within one ulp. -/
theorem scale_round {σ z : ℝ} {k : ℤ} (hk : k ≤ 5) (h1 : 1 / 5 ≤ σ) (h2 : |z - σ| ≤ 1 / 2 ^ 58) :
    |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ k) - σ * 2 ^ k| ≤ ulp (σ * 2 ^ k) := by
  have p := two_zpow_pos k
  have σ0 : 0 < σ := by linarith only [h1]
  have hu := ulp_ge σ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos σ0] at hu
  have hR := faithful (h2.trans (by linarith only [hu, h1]))
  have hz : 19 / 100 ≤ z := by
    have := (abs_le.1 h2).1; linarith only [this, h1]
  have hR0 : 1 / 8 ≤ Model.roundAt fmt z := by
    have g : OnGrid (1 / 8) := by have := onGrid_pow 3 (by norm_num); norm_num at this; exact this
    exact rn_ge g (by linarith only [hz])
  have gR := onGrid_roundAt z
  set R := Model.roundAt fmt z
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hs0 : 0 < σ * 2 ^ k := mul_pos σ0 p
  have hRk : |R * 2 ^ k - σ * 2 ^ k| ≤ ulp σ * 2 ^ k := by
    rw [← sub_mul, abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_right hR p.le
  -- the least ulp
  have umin : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp (σ * 2 ^ k) := by
    obtain ⟨c, hc, hu', -, -⟩ := ulp_spec (σ * 2 ^ k)
    rw [hu']; exact zpow_le_zpow_right₀ (by norm_num) hc
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  -- below the normal range the first error is at most half the least ulp
  have small : σ * 2 ^ k < 2 ^ (-1022 : ℤ) → |R * 2 ^ k - σ * 2 ^ k| ≤ 2 ^ (-1075 : ℤ) := by
    intro h
    have h3 : |σ| < 2 ^ (-1022 - k) := by
      rw [abs_of_pos σ0, zpow_sub₀ (by norm_num), lt_div_iff₀ p]; exact h
    have hk1 : k ≤ -1 := by
      by_contra hc
      have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) (by omega)
      have h5 := mul_le_mul_of_nonneg_left h4 σ0.le
      linarith only [h.trans_le n1, h1, h5]
    have := ulp_le_of_lt σ0.ne' (by omega) h3
    refine hRk.trans ((mul_le_mul_of_nonneg_right this p.le).trans (le_of_eq ?_))
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  by_cases hN : (2 : ℝ) ^ (-1022 : ℤ) ≤ R * 2 ^ k
  · have e : Model.roundAt fmt (R * 2 ^ k) = R * 2 ^ k := by
      rw [roundAt_mul_two_zpow k (by rw [abs_of_pos (by linarith only [hR0])]; exact n1.trans hR0)
        (by rw [abs_of_pos (mul_pos (by linarith only [hR0]) p)]; exact hN), roundAt_of_onGrid gR]
    rw [e]
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · rw [ulp_mul_two_zpow k (by rw [abs_of_pos σ0]; exact n1.trans (by linarith only [h1]))
        (by rw [abs_of_pos hs0]; exact hS)]
      exact hRk
    · have := small (not_le.1 hS)
      have p75 := two_zpow_pos (-1075)
      linarith only [this, umin, e74, p75]
  · refine faithful ?_
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · -- `R` fell just below the power of two `P`, so `z` is near it
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (-1022 - k) := ⟨_, rfl⟩
      have hPk : P * 2 ^ k = 2 ^ (-1022 : ℤ) := by
        rw [hP, ← zpow_add₀ (by norm_num)]; congr 1; ring
      have gP : OnGrid P := by
        have := onGrid_of_int 1 (-1022 - k) (by norm_num) (by omega)
        rwa [Int.cast_one, one_mul, ← hP] at this
      have hRP : R < P := by
        by_contra hc
        exact hN (hPk ▸ mul_le_mul_of_nonneg_right (not_lt.1 hc) p.le)
      have hσP : P ≤ σ := by
        by_contra hc
        have := mul_lt_mul_of_pos_right (not_le.1 hc) p
        rw [hPk] at this; exact absurd hS (not_le.2 this)
      have hzP : z < P := by
        by_contra hc
        exact absurd (rn_ge gP (not_lt.1 hc)) (not_le.2 hRP)
      have hn := round_nearest gP z
      rw [abs_of_pos (by linarith only [hzP] : 0 < P - z)] at hn
      have h3 : |R - σ| ≤ 2 / 2 ^ 58 := by
        have := abs_sub_le R z σ
        have h4 := (abs_le.1 h2).1
        linarith only [this, hn, h2, h4, hσP]
      rw [← sub_mul, abs_mul, abs_of_pos p]
      have h5 : (2 : ℝ) ^ k ≤ 8 * 2 ^ (-1022 : ℤ) := by
        rw [← hPk]
        have := mul_le_mul_of_nonneg_right (hR0.trans hRP.le) p.le
        linarith only [this]
      have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      have h6 := mul_le_mul h3 h5 p.le (by positivity)
      have p75 := two_zpow_pos (-1075)
      rw [e22] at h6
      generalize (2 : ℝ) ^ (-1075 : ℤ) = η' at *
      linarith only [h6, umin, e74, p75]
    · have := small (not_le.1 hS)
      linarith only [this, umin, e74]

end Mathri.Special.Softmax2.F64
