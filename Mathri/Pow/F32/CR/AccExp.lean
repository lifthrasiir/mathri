/-
The exponential of the accurate path of the correctly rounded `powf`: from `Y` within `2^17` of
`(t + 2048)·2^128`, the kernel of the binary64 `exp2` (`Mathri.Exp2.a64KerY`) gives `N = 2^128 + R`
in `[2^128, 2^129)` within `2^23` units of `2^t·2^(128-ie)`, `ie = ⌊Y/2^128⌋ - 2048`: what the output
(`Mathri.Pow.pfOut_spec`) needs.
-/
module

public import Mathri.Exp2.F64.CR.AccKernel
public import Mathri.Pow.F32.Kernel

@[expose] public section

namespace Mathri.Pow

open Mathri.Exp2

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-- `|2^d - 1| ≤ 2^-110·1.4` for `|d| ≤ 2^-111`. -/
private theorem two_rpow_sub_one_111 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 111) :
    |(2 : ℝ) ^ d - 1| ≤ 14 / 10 / 2 ^ 111 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, l2]
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 111 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 111 * (7 / 10) :=
          mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 111 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith only [this, hdL]

/-- **The exponential**: `N = 2^128 + R` lies in `[2^128, 2^129)`, within `2^23` units of
`2^t·2^(128-ie)`. -/
theorem pf_expY {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {t : ℝ}
    (hY : |(Y : ℝ) - (t + 2048) * 2 ^ 128| ≤ 2 ^ 17) :
    2 ^ 128 ≤ 2 ^ 128 + (a64KerY D Y).1 ∧ 2 ^ 128 + (a64KerY D Y).1 < 2 ^ 129 ∧
      |(2 : ℝ) ^ t - ((2 ^ 128 + (a64KerY D Y).1 : ℕ) : ℝ) * (2 : ℝ) ^ (((Y / 2 ^ 128 : ℕ) : ℤ) - 2176)| ≤
        2 ^ 23 * (2 : ℝ) ^ (((Y / 2 ^ 128 : ℕ) : ℤ) - 2176) := by
  obtain ⟨hK1, hK2⟩ := a64KerY_spec hD Y
  set R := (a64KerY D Y).1
  set ie' := Y / 2 ^ 128
  set f : ℝ := ((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128 with hf
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hYd : (Y : ℝ) = (ie' : ℝ) * 2 ^ 128 + (Y % 2 ^ 128 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' Y (2 ^ 128)).symm
  have hf0 : 0 ≤ f := by positivity
  have hf1 : f < 1 := by
    rw [hf, div_lt_one hS]
    exact_mod_cast Nat.mod_lt Y (by positivity)
  set P := (2 : ℝ) ^ f with hP
  have hP1 : 1 ≤ P := by
    have := Mathri.Real.two_rpow_le hf0; rwa [Real.rpow_zero] at this
  have hP2 : P < 2 := by
    have := Mathri.Real.two_rpow_lt hf1; rwa [Real.rpow_one] at this
  -- `N` in `[2^128, 2^129)`
  have hN2 : (2 : ℝ) ^ 128 + R < 2 ^ 129 := by
    have : (2 : ℝ) ^ 128 * P < 2 ^ 128 * 2 := mul_lt_mul_of_pos_left hP2 hS
    linarith only [this, hK2]
  refine ⟨by omega, by exact_mod_cast hN2, ?_⟩
  -- `t = ie + f + ε`, `|ε| ≤ 2^-111`
  set ε : ℝ := t - ((ie' : ℝ) - 2048) - f with hεd
  have hε : ε * 2 ^ 128 = (t + 2048) * 2 ^ 128 - Y := by
    rw [hεd, hYd, hf]; field_simp; ring
  have hε1 : |ε| ≤ 1 / 2 ^ 111 := by
    have : |ε| * 2 ^ 128 ≤ 2 ^ 17 := by
      have e : |ε| * 2 ^ 128 = |ε * 2 ^ 128| := by rw [abs_mul, abs_of_pos hS]
      rw [e, hε, abs_sub_comm]; exact hY
    rw [show (1 : ℝ) / 2 ^ 111 = 2 ^ 17 / 2 ^ 128 by norm_num, le_div_iff₀ hS]; exact this
  have hE := two_rpow_sub_one_111 hε1
  set E := (2 : ℝ) ^ ε with hEd
  set c := (2 : ℝ) ^ ((ie' : ℤ) - 2176) with hc
  have hc0 : 0 < c := zpow_pos (by norm_num) _
  have ht : (2 : ℝ) ^ t = c * 2 ^ 128 * P * E := by
    have e1 : t = (((ie' : ℤ) - 2176 : ℤ) : ℝ) + 128 + f + ε := by rw [hεd]; push_cast; ring
    rw [e1, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add,
      Real.rpow_intCast, hc, show (2 : ℝ) ^ (128 : ℝ) = 2 ^ 128 by norm_num]
  have e2 : (2 : ℝ) ^ t - ((2 ^ 128 + R : ℕ) : ℝ) * c =
      c * (2 ^ 128 * P * (E - 1) + (2 ^ 128 * P - (2 ^ 128 + R))) := by
    rw [ht]; push_cast; ring
  rw [e2, abs_mul, abs_of_pos hc0, mul_comm (2 ^ 23 : ℝ) c]
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  have hPE : |2 ^ 128 * P * (E - 1)| ≤ 2 ^ 129 * (14 / 10 / 2 ^ 111) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128 * P)]
    have : 2 ^ 128 * P ≤ 2 ^ 129 := by linarith only [hP2]
    exact mul_le_mul this hE (abs_nonneg _) (by norm_num)
  have hR : |(2 : ℝ) ^ 128 * P - (2 ^ 128 + R)| ≤ 11 := by
    rw [abs_le]; constructor <;> linarith only [hK1, hK2]
  calc |2 ^ 128 * P * (E - 1) + (2 ^ 128 * P - (2 ^ 128 + R))|
      ≤ |2 ^ 128 * P * (E - 1)| + |2 ^ 128 * P - (2 ^ 128 + R)| := abs_add_le _ _
    _ ≤ 2 ^ 129 * (14 / 10 / 2 ^ 111) + 11 := add_le_add hPE hR
    _ ≤ 2 ^ 23 := by norm_num

end Mathri.Pow
