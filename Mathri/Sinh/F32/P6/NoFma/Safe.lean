/-
No operation of `mathri_tanhf_p6`'s rational kernel without FMA overflows, and `Q` stays above
`1/2`, on `S = a² ∈ [0, 49]` (`t6m_safe`, by `interval`).
-/
module

public import Mathri.Sinh.F32.NoFma.Rat
public import Mathri.Sinh.F32.P6.Coef
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh.NoFma

open Mathri.F32 Mathri.Kernel Mathri.Sinh

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "t6m_unfold" : tactic => `(tactic| simp only [mrSafe, mrA, mrB, mNA, mQm, ratP, ratQ, mEP,
  mEQ, hornerME, hornerMSafe, mD', mD, hornerR, kEs, u, η])

theorem t6m_safe : ∀ S ∈ Set.Icc (0 : ℝ) 49,
    mrSafe [t6p1, t6p2, t6p3] [t6q1, t6q2, t6q3] S := by
  intro S hS
  t6m_unfold
  refine ⟨⟨⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    interval (precision := 80)

end Mathri.Sinh.NoFma
