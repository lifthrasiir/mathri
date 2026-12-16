/-
The rounding certificates of `mathri_tanhf_p6` without FMA, checked by `interval` on
`S = a² ∈ [0, 49]`: the rational kernel's error is within `14·2^-24` of its value (`t6m_round`,
`11·2^-24` with FMA); and at the clamp `7`, `1 - R(7) + 14·2^-24·R(7) ≤ 36·2^-24·tanh 7`
(`t6m_tail`). No operation overflows: `Mathri.Sinh.NoFma.t6m_safe`.
-/
module

public import Mathri.Sinh.F32.NoFma.Rat
public import Mathri.Sinh.F32.RatTanh
public import Mathri.Sinh.F32.P6.NoFma.Safe
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh.NoFma

open Mathri.F32 Mathri.Kernel Mathri.Sinh

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem t6m_round : ∀ S ∈ Set.Icc (0 : ℝ) 49,
    mrA [t6p1, t6p2, t6p3] [t6q1, t6q2, t6q3] S * ratQ [t6q1, t6q2, t6q3] S ≤
      14 / 2 ^ 24 * ratP [t6p1, t6p2, t6p3] S := by
  intro S hS
  t6m_unfold
  interval (precision := 80) (depth := 12)

theorem t6m_tail : 1 - 7 * ratP [t6p1, t6p2, t6p3] (7 ^ 2) / ratQ [t6q1, t6q2, t6q3] (7 ^ 2) +
    14 / 2 ^ 24 * (7 * ratP [t6p1, t6p2, t6p3] (7 ^ 2) / ratQ [t6q1, t6q2, t6q3] (7 ^ 2)) ≤
      36 / 2 ^ 24 * thX 7 := by
  simp only [ratP, ratQ, hornerR, thX]
  interval (precision := 128)

end Mathri.Sinh.NoFma
