/-
The promise of `expf` for a program that is `slow`, or a kernel between the family's ends
(`Mathri.FastM.tabAnyFn_cases`, `tab32Fn_cases`), in any rounding mode.
-/
module

public import Mathri.Exp.Spec
import Mathri.F32.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open FloatLib.Floats
open Mathri.F32 (inf32 ninf32)

theorem expSpec32_of_cases {f g : Binary32 → Binary32} {p : ℤ} (hg : ExpSpec32 g p)
    (h : ∀ x, f x = g x ∨ F32.Fin32 x ∧ |F32.val x| < 885 / 10 ∧ F32.Fin32 (f x) ∧
      |F32.val (f x) - Real.exp (F32.val x)| ≤ 2 ^ p * F32.ulp (Real.exp (F32.val x))) : ExpSpec32 f p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hg
  refine ⟨fun x hx hv => ?_, fun x hx hv => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases h x with e | ⟨-, -, h⟩
    · rw [e]; exact h0 x hx hv
    · exact h
  · rcases h x with e | ⟨-, ha, -⟩
    · rw [e]; exact h1 x hx hv
    · have h1 := (abs_lt.1 ha).2
      exact absurd hv (not_le.2 (by linarith only [h1, Real.log_two_gt_d9]))
  · rcases h x with e | ⟨-, ha, -⟩
    · rw [e]; exact h2 x hx hv
    · have := (abs_lt.1 ha).1
      exact absurd hv (not_le.2 (by linarith only [this, Real.log_two_gt_d9]))
  · rcases h x with e | ⟨hf, -⟩
    · rw [e]; exact h3 x hx
    · exact absurd hf (F32.nan_not_fin hx)
  · exact (h inf32).elim (·.trans h4) fun h => absurd h.1 (by decide)
  · exact (h ninf32).elim (·.trans h5) fun h => absurd h.1 (by decide)

end Mathri.Exp
