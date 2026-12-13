/-
`V` of the accurate path of the binary64 `atanh_cr` (`Mathri.Asinh.atCRV`) against
`u = (1 + a)/(1 - a)` (`atCRV_facts`): `2^376 + 2^350 ≤ V < 2^381`, and `log2 (V/2^376) + K` is within
`2^-142·log2 u` of `log2 u`.

With `P = 2^(376 - K)`, `q = 2M/d = u - 1` and `R·Dd = (1 + e)·2^380`, `|e| ≤ 10^-43`
(`Mathri.Atan.rec_iter`), `V = P + q·P·(1 + e)` exactly (`atCR_V_eq`), so `V/P = u·(1 + δ)` with
`|δ| ≤ 10^-43·(1 - 1/u)`, against `log u ≥ 1 - 1/u` (`atCR_V_log`). The range (`atCR_V_range`) comes
from `q ∈ (2^(t-137), 2^(t-135))`, and below `t = 138` from `q > 2a·(1 + 2^-27)`.
-/
module

public import Mathri.Asinh.F64.CR.AtanhAcc
public import Mathri.Atan.F64.CR.AccThetaRec
public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.Atan

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The logarithm of `V`**: `V = P + q·P·(1 + e)` against `u = 1 + q`. -/
theorem atCR_V_log {P q e V : ℝ} (hP : 0 < P) (hq : 0 < q) (he : |e| ≤ 1 / 10 ^ 43)
    (hV : V = P + q * P * (1 + e)) :
    |Real.logb 2 (V / P) - Real.logb 2 (1 + q)| ≤ Real.logb 2 (1 + q) / 2 ^ 142 := by
  have hu0 : 0 < 1 + q := by linarith only [hq]
  set δ := q / (1 + q) * e with hδd
  have hsplit : V / P = (1 + q) * (1 + δ) := by
    rw [hV, hδd]; field_simp; ring
  have hw0 : 0 ≤ q / (1 + q) := by positivity
  have hw1 : q / (1 + q) ≤ 1 := by rw [div_le_one hu0]; linarith only
  have hδ : |δ| ≤ q / (1 + q) / 10 ^ 43 := by
    rw [hδd, abs_mul, abs_of_nonneg hw0]
    have := mul_le_mul_of_nonneg_left he hw0
    linarith only [this]
  have hδ1 : |δ| ≤ 1 / 256 := by
    have : q / (1 + q) / 10 ^ 43 ≤ 1 / 10 ^ 43 := div_le_div_of_nonneg_right hw1 (by norm_num)
    linarith only [hδ, this]
  have h1δ : 0 < 1 + δ := by linarith only [(abs_le.1 hδ1).1]
  have e : Real.logb 2 (V / P) - Real.logb 2 (1 + q) = Real.logb 2 (1 + δ) := by
    rw [hsplit, Real.logb_mul hu0.ne' h1δ.ne']; ring
  rw [e]
  have hl := Mathri.Real.abs_logb2_one_add_le hδ1
  have hiu : q / (1 + q) = 1 - 1 / (1 + q) := by field_simp; ring
  have hlu : q / (1 + q) / Real.log 2 ≤ Real.logb 2 (1 + q) := by
    rw [Mathri.Real.logb2_eq, hiu]
    exact div_le_div_of_nonneg_right (Mathri.Real.log_bounds hu0).1 Mathri.Real.log2_pos.le
  have hL := Mathri.Real.log2_lt
  have hL0 := Mathri.Real.log2_pos
  have h2 : q / (1 + q) * (10000 / 6932) ≤ q / (1 + q) / Real.log 2 := by
    rw [le_div_iff₀ hL0]
    have : q / (1 + q) * (10000 / 6932) * Real.log 2 ≤ q / (1 + q) * (10000 / 6932) * (6932 / 10000) :=
      mul_le_mul_of_nonneg_left hL.le (by positivity)
    linarith only [this]
  have h3 : 1449 / 1000 * |δ| ≤ 1449 / 1000 * (q / (1 + q) / 10 ^ 43) :=
    mul_le_mul_of_nonneg_left hδ (by norm_num)
  have h4 : 1449 / 1000 * (q / (1 + q) / 10 ^ 43) ≤ q / (1 + q) * (10000 / 6932) / 2 ^ 142 := by
    rw [show 1449 / 1000 * (q / (1 + q) / 10 ^ 43) = q / (1 + q) * (1449 / 1000 / 10 ^ 43) by ring,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) hw0
  have h5 : q / (1 + q) * (10000 / 6932) / 2 ^ 142 ≤ Real.logb 2 (1 + q) / 2 ^ 142 :=
    div_le_div_of_nonneg_right (h2.trans hlu) (by positivity)
  linarith only [hl, h3, h4, h5]

/-- **The range of `V = P + Q·(1 + e)`**. -/
theorem atCR_V_range {P Q e : ℝ} (hP : P ≤ 2 ^ 376) (hQ0 : 0 ≤ Q) (hQ1 : Q < 2 ^ 379)
    (hlo : 2 ^ 376 + 2 ^ 350 ≤ P + Q * (1 - 1 / 10 ^ 43)) (he : |e| ≤ 1 / 10 ^ 43) :
    2 ^ 376 + 2 ^ 350 ≤ P + Q * (1 + e) ∧ P + Q * (1 + e) < 2 ^ 381 := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have k1 : Q * (1 - 1 / 10 ^ 43) ≤ Q * (1 + e) :=
    mul_le_mul_of_nonneg_left (by linarith only [e1]) hQ0
  have k2 : Q * (1 + e) ≤ Q * (1 + 1 / 10 ^ 43) :=
    mul_le_mul_of_nonneg_left (by linarith only [e2]) hQ0
  have k3 : Q * (1 + 1 / 10 ^ 43) < 2 ^ 379 * (1 + 1 / 10 ^ 43) :=
    mul_lt_mul_of_pos_right hQ1 (by norm_num)
  have k4 : (2 : ℝ) ^ 376 + 2 ^ 379 * (1 + 1 / 10 ^ 43) < 2 ^ 381 := by norm_num
  constructor <;> linarith only [k1, k2, k3, k4, hlo, hP]

/-- **`V` exactly**: `P + M·R·2^m = P + (N/d)·(1 + e)`, `N = 2M·P`, `R·d·2^t = (1 + e)·2^380`. -/
theorem atCR_V_eq {M d t K m R : ℕ} (hd : 0 < d) (hm : m + 380 = 376 - K + 1 + t) :
    ((2 ^ (376 - K) + M * R * 2 ^ m : ℕ) : ℝ) =
      2 ^ (376 - K) + ((2 * M * 2 ^ (376 - K) : ℕ) : ℝ) / d *
        (1 + ((R : ℝ) * ((d * 2 ^ t : ℕ) : ℝ) / ((2 : ℝ) ^ 190) ^ 2 - 1)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (2 : ℝ) ^ m * 2 ^ 380 = 2 * 2 ^ (376 - K) * 2 ^ t := by
    rw [← pow_add, ← pow_succ', ← pow_add, hm]
  push_cast
  field_simp
  linear_combination (M : ℝ) * R * d / 2 * e

end Mathri.Asinh
