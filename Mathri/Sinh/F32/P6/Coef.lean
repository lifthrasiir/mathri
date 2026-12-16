/-
The coefficients of `mathri_tanhf_p6`: `tanh a ≈ a·P(a²)/Q(a²)` on `0 ≤ a ≤ 7`, `P` and `Q` of
degree 3 from `1`, fitted (minimax in ulp, with the value at the clamp `7` counted against every
`tanh t`, `t ≥ 7`).
-/
module

public import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-- The words of `p1 … p3` and `q1 … q3`. -/
def t6P : List Nat := [0x3dfc7217, 0x3b16828b, 0x36868e41]
def t6Q : List Nat := [0x3ee9c66f, 0x3cad6ab8, 0x39175994]
/-- The clamp, `7`. -/
def wT6Xc : Nat := 0x40e00000

/-- Their values. -/
noncomputable abbrev t6p1 : ℝ := 16544279 / 134217728
noncomputable abbrev t6p2 : ℝ := 9863819 / 4294967296
noncomputable abbrev t6p3 : ℝ := 8818241 / 2199023255552
noncomputable abbrev t6q1 : ℝ := 15320687 / 33554432
noncomputable abbrev t6q2 : ℝ := 1420631 / 67108864
noncomputable abbrev t6q3 : ℝ := 2479717 / 17179869184

theorem t6P_dec : (∀ d ∈ t6P.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)), Fin32 d) ∧
    (t6P.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))).map val = [t6p1, t6p2, t6p3] := by
  have h := of_decodes_list (ws := t6P) (qs := [16544279 / 134217728, 9863819 / 4294967296,
    8818241 / 2199023255552]) rfl (by decide +kernel)
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [List.map_cons, List.map_nil]; push_cast; rfl

theorem t6Q_dec : (∀ d ∈ t6Q.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)), Fin32 d) ∧
    (t6Q.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))).map val = [t6q1, t6q2, t6q3] := by
  have h := of_decodes_list (ws := t6Q) (qs := [15320687 / 33554432, 1420631 / 67108864,
    2479717 / 17179869184]) rfl (by decide +kernel)
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [List.map_cons, List.map_nil]; push_cast; rfl

theorem t6Xc_dec : Fin32 (ExecFloat.Binary.ofNatBits wT6Xc : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wT6Xc : Binary32) = 7 := by
  have h := of_decodes (w := wT6Xc) (q := 7) (by decide +kernel)
  push_cast at h; exact h

end Mathri.Sinh
