/-
A binary64 value times the rounded `1/π`: about `2.1` units of `2^-53` more, relatively, and one of the
least subnormal.
-/
module

public import Mathri.Complex.Atanh.Final
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Complex.Atanpi

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

/-- The binary64 nearest to `1/π`. -/
def invPi : Binary64 := d64 0x3fd45f306dc9c883

theorem invPi_spec : Fin64 invPi ∧ |val invPi - 1 / Real.pi| ≤ 2 ^ (-53 : ℤ) * (1 / Real.pi) ∧
    |val invPi| ≤ 1 / 2 := by
  have h := F64.of_decodes (w := 0x3fd45f306dc9c883) (q := 5734161139222659 / 18014398509481984)
    (by decide +kernel)
  have hv : val invPi = 5734161139222659 / 18014398509481984 := h.2.trans (by norm_num)
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  refine ⟨h.1, ?_, by rw [hv, abs_of_pos (by norm_num)]; norm_num⟩
  have e : val invPi - 1 / Real.pi = (val invPi * Real.pi - 1) * (1 / Real.pi) := by field_simp
  rw [e, abs_mul, abs_of_pos (show 0 < 1 / Real.pi by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [hv, abs_le]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

/-- **Division by `π`.** -/
theorem piScale {P : Binary64} {V k j : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 20) (hj : 0 ≤ j)
    (hP : Fin64 P ∧ |val P - V| ≤ k * 2 ^ (-53 : ℤ) * |V| + j * 2 ^ (-1074 : ℤ)) :
    Fin64 (P * invPi) ∧ |val (P * invPi) - V / Real.pi| ≤
      (k + 21 / 10) * 2 ^ (-53 : ℤ) * |V / Real.pi| + (1 + j) * 2 ^ (-1074 : ℤ) := by
  obtain ⟨f, e1, e2⟩ := invPi_spec
  have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 10000 := by norm_num
  have hu0 : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  obtain ⟨g, h⟩ := Atanh.scale_ok f e2 (k := k * 2 ^ (-53 : ℤ)) (j := j)
    ((mul_le_mul hk hu hu0.le (by norm_num)).trans (by norm_num)) hj hP
  refine ⟨g, ?_⟩
  have h1 : |V * val invPi - V / Real.pi| ≤ 2 ^ (-53 : ℤ) * |V / Real.pi| := by
    have e : V * val invPi - V / Real.pi = V * (val invPi - 1 / Real.pi) := by ring
    have e' : |V / Real.pi| = |V| * (1 / Real.pi) := by
      rw [abs_div, abs_of_pos Real.pi_pos]; ring
    rw [e, abs_mul, e']
    have := mul_le_mul_of_nonneg_left e1 (abs_nonneg V)
    linarith only [this]
  have h2 := abs_sub_abs_le_abs_sub (V * val invPi) (V / Real.pi)
  have h3 := abs_sub_le (val (P * invPi)) (V * val invPi) (V / Real.pi)
  generalize V / Real.pi = Q at *
  generalize V * val invPi = M at *
  have h4 : (k * 2 ^ (-53 : ℤ) + 101 / 100 * 2 ^ (-53 : ℤ)) * |M| ≤
      (k * 2 ^ (-53 : ℤ) + 101 / 100 * 2 ^ (-53 : ℤ)) * ((1 + 2 ^ (-53 : ℤ)) * |Q|) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
  have h5 : (k + 101 / 100) * 2 ^ (-53 : ℤ) ≤ 22 * (1 / 10000) :=
    mul_le_mul (by linarith only [hk]) hu hu0.le (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hu0.le (abs_nonneg Q))
  have h7 := mul_nonneg hu0.le (abs_nonneg Q)
  generalize (2 : ℝ) ^ (-53 : ℤ) = u at *
  generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
  linarith only [h, h1, h3, h4, h6, h7]

end Mathri.Complex.Atanpi
