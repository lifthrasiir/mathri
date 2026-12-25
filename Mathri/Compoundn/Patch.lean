/-
The special values of `compoundn` (`Mathri.Compoundn.CompoundnEnds`), for any format, carry over from a
program to one that differs from it only on finite `x > -1`, `x ≠ 0`, and `n ≠ 0`.
-/
module

public import Mathri.Compoundn.Spec

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow

variable {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B} {K : PWords}

theorem CompoundnEnds.patch {f f' : B → BitVec 64 → B} (h : CompoundnEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false)
    (H : ∀ x n, f' x n = f x n ∨ (fin x = true ∧ -1 < v x ∧ v x ≠ 0 ∧ n ≠ 0#64)) :
    CompoundnEnds nan fin v bits ofW K f' := by
  have off : ∀ x n, (fin x = true → -1 < v x → v x ≠ 0 → n ≠ 0#64 → False) → f' x n = f x n :=
    fun x n g => (H x n).resolve_right fun ⟨a, b, c, d⟩ => g a b c d
  dsimp only [CompoundnEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  have ff : ∀ {x}, fin x = false → fin x = true → False := fun a b => by rw [a] at b; cases b
  refine ⟨fun x hb => ?_, fun x n hb => ?_, fun x n ha hn0 => ?_, fun x n hx => ?_,
    fun x n fx hx hn0 => ?_, fun x n hx hs hn0 => ?_⟩
  · rw [show f' x 0 = f x 0 from off x 0 fun _ _ _ h0 => h0 rfl]; exact g1 x hb
  · rw [off _ _ fun fx hp _ _ => hb.elim (fun h => lt_asymm hp h.2) (fun h => ff h.1.1 fx)]
    exact g2 x n hb
  · rw [off _ _ fun fx _ _ _ => ff (hn x ha) fx]; exact g3 x n ha hn0
  · rw [off _ _ fun _ _ h0 _ => h0 hx.2]; exact g4 x n hx
  · rw [off _ _ fun _ hp _ _ => hp.ne' hx]; exact g5 x n fx hx hn0
  · rw [off _ _ fun fx _ _ _ => ff hx.1 fx]; exact g6 x n hx hs hn0

end Mathri.Compoundn
