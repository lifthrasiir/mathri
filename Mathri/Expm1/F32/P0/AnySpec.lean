/-
The promise of `expm1f` for a program that is `g`, or a kernel between the family's ends, or the result at a zero
or past the overflow, in any rounding mode.
-/
module

public import Mathri.Expm1.Spec
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.Expm1.F32.P0.DirSpec
import Mathri.Expm1.F32.CR.Spec

@[expose] public section

namespace Mathri.Expm1

open FloatLib.Floats
open Mathri.F32 (inf32 ninf32 zero32)

theorem expm1Spec32_of_cases {f g : Binary32 → Binary32} {p : ℤ} (hg : Expm1Spec32 g p)
    (h : ∀ x, f x = g x ∨ F32.Fin32 x ∧ (F32.val x = 0 ∧ f x = x ∨
      F32.val x ≠ 0 ∧ F32.val x < 128 * Real.log 2 ∧ F32.Fin32 (f x) ∧
        |F32.val (f x) - (Real.exp (F32.val x) - 1)| ≤ 2 ^ p * F32.ulp (Real.exp (F32.val x) - 1) ∨
      128 * Real.log 2 ≤ F32.val x ∧ f x = inf32)) : Expm1Spec32 f p := by
  obtain ⟨h0', h1, h2, hi, hni, h4⟩ := hg
  refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases h x with e | ⟨-, ⟨h0, e⟩ | ⟨-, -, h⟩ | ⟨ht, -⟩⟩
    · rw [e]; exact h0' x hx hv
    · rw [e]
      have e0 : Real.exp (F32.val x) - 1 = 0 := by rw [h0]; simp
      rw [e0, h0, sub_self, abs_zero]
      have := F32.ulp_ge 0
      rw [abs_zero, mul_zero] at this
      exact ⟨hx, by positivity⟩
    · exact h
    · exact absurd hv (not_lt.2 ht)
  · rcases h x with e | ⟨-, ⟨h0, -⟩ | ⟨-, ht, -⟩ | ⟨-, e⟩⟩
    · rw [e]; exact h1 x hx hv
    · rw [h0] at hv; have := Real.log_two_gt_d9; exact absurd hv (by linarith only [this])
    · exact absurd hv (not_le.2 ht)
    · exact e
  · rcases h x with e | ⟨hf, -⟩
    · rw [e]; exact h2 x hx
    · exact absurd hf (F32.nan_not_fin hx)
  · exact (h inf32).elim (·.trans hi) fun h => absurd h.1 (by decide)
  · exact (h ninf32).elim (·.trans hni) fun h => absurd h.1 (by decide)
  · rcases h x with e | ⟨-, ⟨-, e⟩ | ⟨h1, -⟩ | ⟨ht, -⟩⟩
    · rw [e]; exact h4 x hx h0
    · exact e
    · exact absurd h0 h1
    · rw [h0] at ht
      exact absurd ht (not_le.2 (by have := Real.log_two_gt_d9; linarith only [this]))

end Mathri.Expm1
