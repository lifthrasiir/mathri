/-
`hypotf` within `2^16` ulp (`hypotfP16_spec`): the kernel `k4K` puts the larger of `|x|`, `|y|`
first (`k4_core`), and `Mathri.Hypot.F32.coarse_spec` does the rest.
-/
import Mathri.Hypot.F32.P16.Fn

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem k4K_spec {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Fin64 (k4K x y) ∧ 0 ≤ val (k4K x y) ∧
      |val (k4K x y) - norm (F32.val x) (F32.val y)| ≤
        (1 / 400 + 1 / 2 ^ 40) * norm (F32.val x) (F32.val y) := by
  have fa := F32.abs_fin hx
  have fb := F32.abs_fin hy
  have va := F32.val_abs hx
  have vb := F32.val_abs hy
  unfold k4K norm
  by_cases hc : ExecFloat.Binary.abs x < ExecFloat.Binary.abs y
  · simp only [hc, decide_true, ite_true]
    have hle := ((F32.lt_iff fa fb).1 hc).le
    have := k4_core fb fa (by rw [va]; exact abs_nonneg _) hle
    rwa [va, vb, sq_abs, sq_abs, add_comm (F32.val y ^ 2) (F32.val x ^ 2)] at this
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have hle := not_lt.1 (fun h => hc ((F32.lt_iff fa fb).2 h))
    have := k4_core fa fb (by rw [vb]; exact abs_nonneg _) hle
    rwa [va, vb, sq_abs, sq_abs] at this

set_option maxRecDepth 8000 in
/-- **`hypotf` within `2^16` ulp.** -/
theorem hypotfP16_spec : HypotSpec32 hypotfP16 16 := by
  refine coarse_spec (ε := 1 / 400 + 1 / 2 ^ 40) (fun x y hx hy => k4K_spec hx hy) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_
  · intro x y hx hy hx0 hy0
    unfold k4K
    rw [abs_zero_word hx hx0, abs_zero_word hy hy0]
    decide
  · rw [max32_def, ovf32_def]; norm_num

end Mathri.Hypot.F32
