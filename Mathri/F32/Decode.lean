/-
Binary32 constants checked by evaluation: `decodes w q` says the binary32 of word `w` is finite
with exact value `q`, a `Bool` that `decide +kernel` settles.
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The binary32 word `w` is finite with exact value `q`. -/
def decodes (w : Nat) (q : ℚ) : Bool :=
  ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) == some q

theorem of_decodes {w : Nat} {q : ℚ} (h : decodes w q = true) :
    Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary32) = q := by
  have h' : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) = some q := by
    simpa [decodes] using h
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary32)) h',
    ExecFloat.Binary.toReal_of_toRat?_eq_some h'⟩

theorem of_decodes_list {ws : List Nat} {qs : List ℚ} (hl : ws.length = qs.length)
    (h : (ws.zip qs).all (fun wq => decodes wq.1 wq.2) = true) :
    (∀ d ∈ ws.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)), Fin32 d) ∧
      (ws.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))).map val = qs.map (↑) := by
  induction ws generalizing qs with
  | nil => cases qs <;> simp_all
  | cons w ws ih =>
    cases qs with
    | nil => simp at hl
    | cons q qs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hw, hws⟩ := of_decodes h.1
      obtain ⟨h1, h2⟩ := ih (by simpa using hl) h.2
      refine ⟨?_, ?_⟩
      · intro d hd
        simp only [List.map_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hw
        · exact h1 d hd
      · simp only [List.map_cons, List.map_map] at h2 ⊢
        rw [hws]
        simpa using h2

end Mathri.F32
