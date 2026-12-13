/-
The error of `tanf` before its final rounding. The kernel of the correctly rounded `sinf`
(`Mathri.Sin.crKer_spec`) gives `s` within `25·2^-54·|S| + η` of `S = sin x`, and at the table
entry `k + 64` gives `c` within `25·2^-54·|C| + η` of `C = cos x`, for the same reduction. Then
`q = RN(s/c)` is within

    2^-48·|tan x| + 2·η·(1 + |tan x|)/|cos x|

of `tan x` (`tf_real`), once `η ≤ 2^-20·|cos x|`: `s/c - S/C = ((s - S)·C - S·(c - C))/(c·C)`.
-/
module

public import Mathri.Tan.Quot

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.F64 FloatLib.Floats

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, on real numbers. -/
theorem tf_real {S C s c q η : ℝ} (hSlo : 1 / 2 ^ 61 ≤ |S|) (hC0 : 0 < |C|) (hC1 : |C| ≤ 1)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|)
    (hs : |s - S| ≤ 25 / 2 ^ 54 * |S| + η) (hc : |c - C| ≤ 25 / 2 ^ 54 * |C| + η)
    (hq : |q - s / c| ≤ 1 / 9007199254740992 * |s / c| + 1 / 2 ^ 200) :
    c ≠ 0 ∧ |q - S / C| ≤ 1 / 2 ^ 48 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  set a := |S| with ha
  set k := |C| with hk
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hSlo
  have hCne : C ≠ 0 := abs_pos.1 hC0
  -- `|c| ≥ (1 - 2^-19)·|C|`
  have hc1 : (1 - 1 / 2 ^ 19) * k ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c; rw [abs_sub_comm] at this; linarith
  have hcpos : 0 < |c| := lt_of_lt_of_le (by positivity) hc1
  have hcne : c ≠ 0 := abs_pos.1 hcpos
  refine ⟨hcne, ?_⟩
  set T := |S / C| with hT
  have hTe : T = a / k := abs_div S C
  have hTk : T * k = a := by rw [hTe]; field_simp
  have hT0 : 0 < T := by rw [hTe]; positivity
  have hTlo : 1 / 2 ^ 61 ≤ T := by
    rw [hTe, le_div_iff₀ hC0]; nlinarith
  set A := η * (1 + T) / k with hA
  have hA0 : 0 ≤ A := by positivity
  -- `D = s/c - S/C`
  set D := s / c - S / C with hD
  set N := 50 / 2 ^ 54 * (a * k) + η * (a + k) with hN
  have hnum : |(s - S) * C - S * (c - C)| ≤ N := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hs hC0.le
    have h2 := mul_le_mul_of_nonneg_left hc ha0.le
    rw [hN]; nlinarith
  have hDe : D * (c * C) = (s - S) * C - S * (c - C) := by
    rw [hD]; field_simp; ring
  have hDc : |D| * (|c| * k) ≤ N := by
    rw [← abs_mul, ← abs_mul, hDe]; exact hnum
  have hNe : N = (50 / 2 ^ 54 * T + A) * (k * k) := by
    rw [hN, hA, ← hTk]; field_simp; ring
  have hD1 : |D| * (1 - 1 / 2 ^ 19) ≤ 50 / 2 ^ 54 * T + A := by
    have hkk : 0 < k * k := by positivity
    have h3 : |D| * ((1 - 1 / 2 ^ 19) * k * k) ≤ |D| * (|c| * k) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hc1 hC0.le
    have h4 : |D| * (1 - 1 / 2 ^ 19) * (k * k) ≤ (50 / 2 ^ 54 * T + A) * (k * k) := by
      rw [← hNe]; nlinarith
    exact le_of_mul_le_mul_right h4 hkk
  have hD2 : |D| ≤ (1 + 1 / 2 ^ 18) * (50 / 2 ^ 54 * T + A) := by
    have := abs_nonneg D; nlinarith
  -- `q`
  have hsc : |s / c| ≤ T + |D| := by
    have : s / c = S / C + D := by rw [hD]; ring
    rw [this]; exact abs_add_le _ _
  have e : q - S / C = (q - s / c) + D := by rw [hD]; ring
  rw [e]
  have := abs_add_le (q - s / c) D
  have hη : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 139 * T := by linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, for the binary64 division `s / c`. -/
theorem tf_div {s c : Binary64} {S C η : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|)
    (hs : |val s - S| ≤ 25 / 2 ^ 54 * |S| + η) (hc : |val c - C| ≤ 25 / 2 ^ 54 * |C| + η) :
    Fin64 (s / c) ∧
      |val (s / c) - S / C| ≤ 1 / 2 ^ 48 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  have hc1 : 1 / 2 ^ 62 ≤ |val c| := by
    have := abs_sub_abs_le_abs_sub C (val c); rw [abs_sub_comm] at this; linarith
  have hc0 : val c ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hc1)
  have hs2 : |val s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val s) S; linarith
  have hQ : |val s / val c| ≤ 2 ^ 63 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc1)]
    calc |val s| ≤ 2 := hs2
      _ = 2 ^ 63 * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ 63 * |val c| := by gcongr
  have fq : Fin64 (s / c) := div_fin fs fc hc0 (hQ.trans (by norm_num))
  have eq := tq_rnd (val s / val c)
  rw [← div_val fc fq] at eq
  exact ⟨fq, (tf_real hSlo (lt_of_lt_of_le (by norm_num) hClo) hC1 hη0 hηC hs hc eq).2⟩

end Mathri.Tan
