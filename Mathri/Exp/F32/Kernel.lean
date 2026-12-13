/-
The binary64 kernel of the binary32 `exp` (`Mathri.Exp.efKerF`): within `13·2^-55·e^x` of `e^x`
for `-150 < x/log 2 < 130` (`efKer_spec`): up to `130` for the hyperbolic functions, whose
results overflow from `x ≈ 129·log 2` on.

The reduction (`Mathri.Exp.ef_red`) gives `k` and `r` with `|r - (x/log 2 - k/64)| ≤ 2^-59`, and
the core of `exp2` (`Mathri.Exp2.e2Core_spec`) computes `2^(k/64 + r)` within `3·2^-53`. The
reduction's error moves `2^(k/64 + r)` by a factor `2^d`, `|2^d - 1| ≤ 1.4·2^-59`.
-/
module

public import Mathri.Exp.F32.Red
public import Mathri.Exp2.F32.Kernel
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The obligations of an instance: those of `exp2`'s core and those of `1/log 2 ≈ IH + IL`. -/
structure EfInst (E : EfWords) (c1 c2 c3 c4 c5 : ℚ) (n : ℕ) (il : ℚ) : Prop where
  base : E2Inst E.W c1 c2 c3 c4 c5
  red : EfRedInst E n il

/-- `|2^d - 1| ≤ 1.4·|d|` for small `d`. -/
private theorem two_rpow_sub_one_small {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 59) :
    |(2 : ℝ) ^ d - 1| ≤ 14 / 10 / 2 ^ 59 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 59 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 59 * (7 / 10) :=
          mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 59 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

/-- **The kernel.** -/
theorem efKer_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 130) :
    Fin64 (efKerF E x) ∧
      |val (efKerF E x) - Real.exp (F32.val x)| ≤ 13 / 2 ^ 55 * Real.exp (F32.val x) := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := ef_red hI.red hx hlo hhi
  obtain ⟨hf, hc⟩ := e2Core_spec hI.base (toNatBits_lt64 _) (by omega) hk2 hbits hrf hra
  refine ⟨hf, ?_⟩
  set y := val (efKerF E x)
  set r := val (extF x * f64w E.wIH - (extF x * f64w E.wIH + f64w wSH - f64w wSH) +
    extF x * f64w E.wIL)
  set X := F32.val x / Real.log 2 with hXd
  set A := (2 : ℝ) ^ ((k : ℝ) / 64 + r) with hAd
  set B := Real.exp (F32.val x) with hBd
  have hB : B = 2 ^ X := Mathri.Real.exp_eq_two_rpow _
  have hB0 : 0 < B := Real.exp_pos _
  have hAB : A = B * 2 ^ ((k : ℝ) / 64 + r - X) := by
    rw [hB, hAd, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hd : |(k : ℝ) / 64 + r - X| ≤ 1 / 2 ^ 59 := by
    rw [show (k : ℝ) / 64 + r - X = r - (X - k / 64) by ring]; exact hrd
  have hε := two_rpow_sub_one_small hd
  set ε := (2 : ℝ) ^ ((k : ℝ) / 64 + r - X) - 1 with hεd
  have hAB' : A - B = B * ε := by rw [hAB, hεd]; ring
  have hA : A ≤ B * (1 + 14 / 10 / 2 ^ 59) := by
    have : A = B + B * ε := by linarith
    rw [this]
    have : B * ε ≤ B * (14 / 10 / 2 ^ 59) :=
      mul_le_mul_of_nonneg_left ((le_abs_self ε).trans hε) hB0.le
    linarith
  have hyA : |y - A| ≤ 3 / 2 ^ 53 * A := hc
  have h2 : |A - B| ≤ B * (14 / 10 / 2 ^ 59) := by
    rw [hAB', abs_mul, abs_of_pos hB0]; exact mul_le_mul_of_nonneg_left hε hB0.le
  have h3 : 3 / 2 ^ 53 * A ≤ 3 / 2 ^ 53 * (B * (1 + 14 / 10 / 2 ^ 59)) :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have h4 := abs_sub_le y A B
  have h5 : (3 : ℝ) / 2 ^ 53 * (1 + 14 / 10 / 2 ^ 59) + 14 / 10 / 2 ^ 59 ≤ 13 / 2 ^ 55 := by norm_num
  have h6 : 3 / 2 ^ 53 * (B * (1 + 14 / 10 / 2 ^ 59)) + B * (14 / 10 / 2 ^ 59) ≤ 13 / 2 ^ 55 * B := by
    have := mul_le_mul_of_nonneg_right h5 hB0.le
    linarith only [this]
  linarith only [h4, hyA, h2, h3, h6]
end Mathri.Exp
