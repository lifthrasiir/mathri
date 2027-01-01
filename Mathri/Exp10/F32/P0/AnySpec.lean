/-
The promise of `exp10f` for a program that is `slow`, or a kernel between the family's ends
(`Mathri.FastM.tabAnyFn_cases`, `tab32Fn_cases`), in any rounding mode.
-/
module

public import Mathri.Exp10.Spec
import Mathri.F32.Class
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10

open FloatLib.Floats
open Mathri.F32 (inf32 ninf32)

private theorem log10_rough : (23 / 10 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2303 / 1000 := by
  obtain ⟨h1, h2⟩ := ln10_mem
  have n1 : (23 / 10 : ℝ) ≤ (ln10Lo : ℚ) := by unfold ln10Lo; push_cast; norm_num
  have n2 : ((ln10Hi : ℚ) : ℝ) ≤ 2303 / 1000 := by unfold ln10Hi; push_cast; norm_num
  exact ⟨n1.trans h1, h2.trans n2⟩

theorem exp10Spec32_of_cases {f g : Binary32 → Binary32} {p : ℤ} (hg : Exp10Spec32 g p)
    (h : ∀ x, f x = g x ∨ F32.Fin32 x ∧ |F32.val x| < 385 / 10 ∧ F32.Fin32 (f x) ∧
      |F32.val (f x) - (10 : ℝ) ^ F32.val x| ≤ 2 ^ p * F32.ulp ((10 : ℝ) ^ F32.val x)) : Exp10Spec32 f p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hg
  obtain ⟨LT, LT'⟩ := log10_rough
  refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases h x with e | ⟨-, -, h⟩
    · rw [e]; exact h0 x hx hv
    · exact h
  · rcases h x with e | ⟨-, ha, -⟩
    · rw [e]; exact h1 x hx hv
    · have h1 := (abs_lt.1 ha).2
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < Real.log 10 by linarith only [LT])
      exact absurd hv (not_le.2 (by linarith only [h2, LT', Real.log_two_gt_d9]))
  · rcases h x with e | ⟨-, ha, -⟩
    · rw [e]; exact h2 x hx hv
    · have := (abs_lt.1 ha).1
      have h2 := mul_lt_mul_of_pos_right this (show 0 < Real.log 10 by linarith only [LT])
      exact absurd hv (not_le.2 (by linarith only [h2, LT', Real.log_two_gt_d9]))
  · rcases h x with e | ⟨hf, -⟩
    · rw [e]; exact h3 x hx
    · exact absurd hf (F32.nan_not_fin hx)
  · exact (h inf32).elim (·.trans h4) fun h => absurd h.1 (by decide)
  · exact (h ninf32).elim (·.trans h5) fun h => absurd h.1 (by decide)

end Mathri.Exp10
