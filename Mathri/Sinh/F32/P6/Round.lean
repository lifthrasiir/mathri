/-
The rounding certificates of `mathri_tanhf_p6`, checked by `interval` on `S = a² ∈ [0, 49]`: the
rational kernel's error is within `11·2^-24` of its value (`t6_round`); and at the clamp `7`,
`1 - R(7) + Kr·R(7) ≤ 33·2^-24·tanh 7` (`t6_tail`). No operation overflows: `Mathri.Sinh.t6_safe`.
-/
module

public import Mathri.Sinh.F32.Rat
public import Mathri.Sinh.F32.RatTanh
public import Mathri.Sinh.F32.P6.Safe
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem t6_round : ∀ S ∈ Set.Icc (0 : ℝ) 49,
    rA [t6p1, t6p2, t6p3] [t6q1, t6q2, t6q3] S * ratQ [t6q1, t6q2, t6q3] S ≤
      11 / 2 ^ 24 * ratP [t6p1, t6p2, t6p3] S := by
  intro S hS
  t6_unfold
  interval (precision := 80) (depth := 12)

theorem t6_tail : 1 - 7 * ratP [t6p1, t6p2, t6p3] (7 ^ 2) / ratQ [t6q1, t6q2, t6q3] (7 ^ 2) +
    11 / 2 ^ 24 * (7 * ratP [t6p1, t6p2, t6p3] (7 ^ 2) / ratQ [t6q1, t6q2, t6q3] (7 ^ 2)) ≤
      33 / 2 ^ 24 * thX 7 := by
  simp only [ratP, ratQ, hornerR, thX]
  interval (precision := 128)

end Mathri.Sinh
