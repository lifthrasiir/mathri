/-
The ends of the range of the binary64 `erfc`: `+0` from `27.25` (`erfc x ≤ 2^-1074`, so `0` is
within an ulp) and `2` up to `-95/16` (`erfc x > 2 - 2^-54`).
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.Erf.F64.Range
import Mathri.Real.Erfcx
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Numerics

/-- `erfc x ≤ e^(-x²)/32 < 2^-1074` from `27.25`. -/
theorem erfc_zero64 {x : ℝ} (hx : 109 / 4 ≤ x) : erfc x ≤ 2 ^ (-1074 : ℤ) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  rw [Mathri.Real.erfc_eq_exp_mul_erfcx]
  have hm := mul_erfcx_le hx0
  have hpi : (6 / 5 : ℝ) ≤ √Real.pi := by
    rw [show (6 / 5 : ℝ) = √((6 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by have := Real.pi_gt_three; norm_num; linarith only [this])
  have hE : 0 ≤ erfcx x := (erfcx_pos x).le
  -- `erfcx x ≤ 1/32`
  have h32 : erfcx x ≤ 1 / 32 := by
    have h1 : 1 / √Real.pi ≤ 5 / 6 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hpi]
    have h2 : 109 / 4 * erfcx x ≤ x * erfcx x := mul_le_mul_of_nonneg_right hx hE
    linarith only [hm, h1, h2]
  -- `e^(-x²) ≤ 2^-1069`
  have hl := Real.log_two_lt_d9
  have hexp : Real.exp (-x ^ 2) ≤ 2 ^ (-1069 : ℤ) := by
    have hxx : (109 / 4 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    push_cast
    linarith only [hxx, hl]
  have := mul_le_mul hexp h32 hE (by positivity)
  refine this.trans (le_of_eq ?_)
  rw [show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num

/-- `+0` from `27.25`. -/
theorem c64_zero {x : Binary64} (hx : 109 / 4 ≤ val x) :
    Fin64 (f64w 0) ∧ |val (f64w 0) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  refine ⟨f, ?_⟩
  push_cast at v
  rw [v, zero_sub, abs_neg, abs_of_pos (erfc_pos _)]
  exact (erfc_zero64 hx).trans (ulp64_ge_min _)

/-- `2` up to `-95/16`. -/
theorem c64_two {x : Binary64} (hx : val x ≤ -(95 / 16)) :
    Fin64 (f64w wTwo) ∧ |val (f64w wTwo) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  obtain ⟨f, v⟩ := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  refine ⟨f, ?_⟩
  push_cast at v
  obtain ⟨h1, h2⟩ := Erf.erf_big64 (x := -val x) (by linarith only [hx])
  rw [erf_neg] at h1 h2
  have he : erfc (val x) = 1 - erf (val x) := rfl
  have hu := ulp_ge (erfc (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, he,
    abs_of_pos (by linarith only [h1] : (0 : ℝ) < 1 - erf (val x))] at hu
  rw [v, he, abs_of_pos (by linarith only [h2] : (0 : ℝ) < 2 - (1 - erf (val x)))]
  linarith only [hu, h1, h2]

end Mathri.Erfc
