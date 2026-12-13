/-
The binary64 kernel of the binary32 `exp` in any rounding mode `m` (`Mathri.Exp.efKerM`): within
`2^-45·e^x` of `e^x` for `-150 < x/log 2 < 129` (`efKerM_spec`), from the reduction in any mode
(`efRedM`: `|r - (x/log 2 - k/64)| ≤ 2^-56`) and the core in any mode (`e2CoreM_spec`, within
`2^-46`).
-/
import Mathri.Exp.F32.Kernel
import Mathri.Exp.F32.AnyMode.Red
import Mathri.Exp2.F32.AnyMode.Kernel

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.IR (Mode)

/-- `|2^d - 1| ≤ 1.4·2^-56` for `|d| ≤ 2^-56`. -/
theorem two_rpow_sub_one_small56 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 56) :
    |(2 : ℝ) ^ d - 1| ≤ 14 / 10 / 2 ^ 56 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 56 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 56 * (7 / 10) :=
          mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 56 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

/-- **The kernel in any mode.** -/
theorem efKerM_spec (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true)
    {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 129) :
    Fin64 (efKerM m E x) ∧
      |val (efKerM m E x) - Real.exp (F32.val x)| ≤ 1 / 2 ^ 45 * Real.exp (F32.val x) := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := efRedM m hI.red hx hlo hhi
  obtain ⟨hf, hc⟩ := e2CoreM_spec m hI.base hP (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, ?_⟩
  set y := val (efKerM m E x)
  set r := val (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
          (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
        (mul64M m (extM m x) (f64w E.wIL)))
  set X := F32.val x / Real.log 2 with hXd
  set A := (2 : ℝ) ^ ((k : ℝ) / 64 + r) with hAd
  set B := Real.exp (F32.val x) with hBd
  have hB : B = 2 ^ X := Mathri.Real.exp_eq_two_rpow _
  have hB0 : 0 < B := Real.exp_pos _
  have hAB : A = B * 2 ^ ((k : ℝ) / 64 + r - X) := by
    rw [hB, hAd, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hd : |(k : ℝ) / 64 + r - X| ≤ 1 / 2 ^ 56 := by
    rw [show (k : ℝ) / 64 + r - X = r - (X - k / 64) by ring]; exact hrd
  have hε := two_rpow_sub_one_small56 hd
  set ε := (2 : ℝ) ^ ((k : ℝ) / 64 + r - X) - 1 with hεd
  have hAB' : A - B = B * ε := by rw [hAB, hεd]; ring
  have hA : A ≤ B * (1 + 14 / 10 / 2 ^ 56) := by
    have : A = B + B * ε := by linarith
    rw [this]
    have : B * ε ≤ B * (14 / 10 / 2 ^ 56) :=
      mul_le_mul_of_nonneg_left ((le_abs_self ε).trans hε) hB0.le
    linarith
  have hyA : |y - A| ≤ 1 / 2 ^ 46 * A := hc
  have h2 : |A - B| ≤ B * (14 / 10 / 2 ^ 56) := by
    rw [hAB', abs_mul, abs_of_pos hB0]; exact mul_le_mul_of_nonneg_left hε hB0.le
  have h3 : 1 / 2 ^ 46 * A ≤ 1 / 2 ^ 46 * (B * (1 + 14 / 10 / 2 ^ 56)) :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have h4 := abs_sub_le y A B
  have h5 : (1 : ℝ) / 2 ^ 46 * (1 + 14 / 10 / 2 ^ 56) + 14 / 10 / 2 ^ 56 ≤ 1 / 2 ^ 45 := by norm_num
  have h6 : 1 / 2 ^ 46 * (B * (1 + 14 / 10 / 2 ^ 56)) + B * (14 / 10 / 2 ^ 56) ≤ 1 / 2 ^ 45 * B := by
    have := mul_le_mul_of_nonneg_right h5 hB0.le
    linarith only [this]
  linarith only [h4, hyA, h2, h3, h6]

end Mathri.Exp
