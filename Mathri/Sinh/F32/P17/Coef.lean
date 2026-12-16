/-
The coefficients of `mathri_tanhf_p17`: `tanh a ≈ a + a³·H(a²)` on `0 ≤ a ≤ Xc`,
`Xc = 0x40266666 ≈ 2.6`, `H` of degree 3 (relative minimax, with the value at the clamp counted
against every `tanh t`, `t ≥ Xc`).
-/
module

public import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-- The words of `h0 … h3`. -/
def t17C : Nat := 0xbe9b7b59
def t17Cs : List Nat := [0x3d9d310d, 0xbc2c4123, 0x3a139a3e]
/-- The clamp, `≈ 2.6`. -/
def wT17Xc : Nat := 0x40266666

/-- Their values. -/
noncomputable abbrev t17h0 : ℝ := -10189657 / 33554432
noncomputable abbrev t17h1 : ℝ := 10301709 / 134217728
noncomputable abbrev t17h2 : ℝ := -11288867 / 1073741824
noncomputable abbrev t17h3 : ℝ := 4836639 / 8589934592
noncomputable abbrev t17Xc : ℝ := 5452595 / 2097152

theorem t17C_dec : Fin32 (ExecFloat.Binary.ofNatBits t17C : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits t17C : Binary32) = t17h0 := by
  have h := of_decodes (w := t17C) (q := -10189657 / 33554432) (by decide +kernel)
  push_cast at h; exact h

theorem t17Cs_dec :
    (∀ d ∈ t17Cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)), Fin32 d) ∧
    (t17Cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))).map val =
      [t17h1, t17h2, t17h3] := by
  have h := of_decodes_list (ws := t17Cs) (qs := [10301709 / 134217728,
    -11288867 / 1073741824, 4836639 / 8589934592]) rfl (by decide +kernel)
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [List.map_cons, List.map_nil]; push_cast; rfl

theorem t17Xc_dec : Fin32 (ExecFloat.Binary.ofNatBits wT17Xc : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wT17Xc : Binary32) = t17Xc := by
  have h := of_decodes (w := wT17Xc) (q := 5452595 / 2097152) (by decide +kernel)
  push_cast at h; exact h

end Mathri.Sinh
