/-
No operation of `mathri_tanhf_p6`'s rational kernel overflows, and `Q` stays above `1/2`, on
`S = a² ∈ [0, 49]` (`t6_safe`, by `interval`).
-/
module

public import Mathri.Sinh.F32.Rat
public import Mathri.Sinh.F32.P6.Coef
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "t6_unfold" : tactic => `(tactic| simp only [rSafe, rA, rB, ratNA, ratQm, ratP, ratQ, ratEP,
  ratEQ, hornerE, hornerR, hornerSafe, kEs, u, η])

theorem t6_safe : ∀ S ∈ Set.Icc (0 : ℝ) 49,
    rSafe [t6p1, t6p2, t6p3] [t6q1, t6q2, t6q3] S := by
  intro S hS
  t6_unfold
  refine ⟨⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩ <;>
    interval (precision := 80)

end Mathri.Sinh
