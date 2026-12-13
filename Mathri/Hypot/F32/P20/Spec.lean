/-
`hypotf` within `2^20` ulp (`hypotfP20_spec`): the kernel `abK` picks the larger of `|x|`, `|y|`
(`ab_core`), and `Mathri.Hypot.F32.coarse_spec` does the rest.
-/
module

public import Mathri.Hypot.F32.P20.Fn

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem abK_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Fin64 (abK x y) ∧ 0 ≤ val (abK x y) ∧
      |val (abK x y) - norm (F32.val x) (F32.val y)| ≤
        (1 / 25 + 1 / 2 ^ 40) * norm (F32.val x) (F32.val y) := by
  have fa := F32.abs_fin hx
  have fb := F32.abs_fin hy
  have va := F32.val_abs hx
  have vb := F32.val_abs hy
  unfold abK norm
  by_cases hc : ExecFloat.Binary.abs x < ExecFloat.Binary.abs y
  · simp only [hc, decide_true, ite_true]
    have hle := ((F32.lt_iff fa fb).1 hc).le
    have := ab_core fb fa (by rw [va]; exact abs_nonneg _) hle
    rwa [va, vb, sq_abs, sq_abs, add_comm (F32.val y ^ 2) (F32.val x ^ 2)] at this
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have hle := not_lt.1 (fun h => hc ((F32.lt_iff fa fb).2 h))
    have := ab_core fa fb (by rw [vb]; exact abs_nonneg _) hle
    rwa [va, vb, sq_abs, sq_abs] at this

set_option maxRecDepth 8000 in
/-- **`hypotf` within `2^20` ulp.** -/
theorem hypotfP20_spec : HypotSpec32 hypotfP20 20 := by
  refine coarse_spec (ε := 1 / 25 + 1 / 2 ^ 40) (fun x y hx hy => abK_spec hx hy) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_
  · intro x y hx hy hx0 hy0
    unfold abK
    rw [abs_zero_word hx hx0, abs_zero_word hy hy0]
    decide
  · rw [max32_def, ovf32_def]; norm_num

end Mathri.Hypot.F32
