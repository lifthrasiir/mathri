/-
The rounding certificates of `mathri_tanhf_p17` without FMA, checked by `interval` on
`S = a² ∈ [0, Xc²]`: no operation overflows (`t17m_safe`), and the kernel's error is within
`64·2^-24` of its value (`t17m_round`), the allowance of the FMA kernel (`Mathri.Sinh.t17_round`).
-/
module

public import Mathri.Sinh.F32.NoFma.OddPoly
public import Mathri.Sinh.F32.P17.Coef
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh.NoFma

open Mathri.F32 Mathri.Kernel

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "t17m_unfold" : tactic => `(tactic| simp only [mkSafe, mkA, mkB, mα, mβ, mγ, mQ, mE,
  hornerME, hornerMSafe, mD', mD, hornerR, kEs, u, η])

theorem t17m_safe : ∀ S ∈ Set.Icc (0 : ℝ) (t17Xc ^ 2),
    mkSafe t17h0 [t17h1, t17h2, t17h3] S := by
  intro S hS
  t17m_unfold
  refine ⟨⟨⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> interval (precision := 80)

theorem t17m_round : ∀ S ∈ Set.Icc (0 : ℝ) (t17Xc ^ 2),
    mkA t17h0 [t17h1, t17h2, t17h3] S ≤ 64 / 2 ^ 24 * (1 + S * hornerR S t17h0 [t17h1, t17h2, t17h3]) ∧
      mkB t17h0 [t17h1, t17h2, t17h3] S ≤ 1 / 2 ^ 148 := by
  intro S hS
  t17m_unfold
  constructor <;> interval (precision := 80)

end Mathri.Sinh.NoFma
