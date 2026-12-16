/-
The rounding certificates of `mathri_tanhf_p17`, checked by `interval` on `S = a² ∈ [0, Xc²]`:
the kernel's error is within `64·2^-24` of its value (`t17_round`); and at the clamp `Xc`,
`1 - R(Xc) + Kr·R(Xc) ≤ 100100·2^-24·tanh Xc` (`t17_tail`).
-/
module

public import Mathri.Sin.F32.OddPoly
public import Mathri.Sinh.F32.RatTanh
public import Mathri.Sinh.F32.P17.Coef
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem t17_round : ∀ S ∈ Set.Icc (0 : ℝ) (t17Xc ^ 2),
    kA t17h0 [t17h1, t17h2, t17h3] S ≤ 64 / 2 ^ 24 * (1 + S * hornerR S t17h0 [t17h1, t17h2, t17h3]) ∧
      kB t17h0 [t17h1, t17h2, t17h3] S ≤ 1 / 2 ^ 148 := by
  intro S hS
  simp only [kA, kB, kEs, hornerE, hornerR, u, η] at hS ⊢
  constructor <;> interval (precision := 80)

theorem t17_tail : 1 - oddPolyR t17h0 [t17h1, t17h2, t17h3] t17Xc +
    64 / 2 ^ 24 * oddPolyR t17h0 [t17h1, t17h2, t17h3] t17Xc ≤ 100100 / 2 ^ 24 * thX t17Xc := by
  simp only [oddPolyR, hornerR, thX]
  interval (precision := 128)

end Mathri.Sinh
