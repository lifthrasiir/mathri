/-
The special values of `rootn` (`Mathri.Rootn.RootnEnds`), for any format, carry over from a program to
one that differs from it only on finite `x > 0` and `n ≠ 0` (`RootnEnds.patch`), or on finite `x ≠ 0` and
`n ≠ 0`, odd for `x < 0` (`RootnEnds.patchOdd`).
-/
module

public import Mathri.Rootn.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow

variable {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B} {K : PWords}

theorem RootnEnds.patch {f f' : B → BitVec 64 → B} (h : RootnEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false)
    (H : ∀ x n, f' x n = f x n ∨ (fin x = true ∧ 0 < v x ∧ n ≠ 0#64)) :
    RootnEnds nan fin v bits ofW K f' := by
  have off : ∀ x n, (fin x = true → 0 < v x → n ≠ 0#64 → False) → f' x n = f x n :=
    fun x n g => (H x n).resolve_right fun ⟨a, b, c⟩ => g a b c
  dsimp only [RootnEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  have ff : ∀ {x}, fin x = false → fin x = true → False := fun a b => by rw [a] at b; cases b
  refine ⟨fun x => ?_, fun x n ha => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 hs ho => ?_,
    fun x n hx hn0 hs => ?_, fun x n fx hx hn0 ho => ?_⟩
  · rw [show f' x 0 = f x 0 from off x 0 fun _ _ h0 => h0 rfl]; exact g1 x
  · rw [off _ _ fun fx _ _ => ff (hn x ha) fx]; exact g2 x n ha
  · rw [off _ _ fun _ hp _ => hp.ne' hx.2]; exact g3 x n hx hn0
  · rw [off _ _ fun fx _ _ => ff hx.1 fx]; exact g4 x n hx hn0 hs ho
  · rw [off _ _ fun fx _ _ => ff hx.1 fx]; exact g5 x n hx hn0 hs
  · rw [off _ _ fun _ hp _ => lt_asymm hp hx]; exact g6 x n fx hx hn0 ho

theorem RootnEnds.patchOdd {f f' : B → BitVec 64 → B} (h : RootnEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false)
    (H : ∀ x n, f' x n = f x n ∨ (fin x = true ∧ v x ≠ 0 ∧ n ≠ 0#64 ∧ (v x < 0 → OddN n))) :
    RootnEnds nan fin v bits ofW K f' := by
  have off : ∀ x n, (fin x = true → v x ≠ 0 → n ≠ 0#64 → (v x < 0 → OddN n) → False) → f' x n = f x n :=
    fun x n g => (H x n).resolve_right fun ⟨a, b, c, d⟩ => g a b c d
  dsimp only [RootnEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  have ff : ∀ {x}, fin x = false → fin x = true → False := fun a b => by rw [a] at b; cases b
  refine ⟨fun x => ?_, fun x n ha => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 hs ho => ?_,
    fun x n hx hn0 hs => ?_, fun x n fx hx hn0 ho => ?_⟩
  · rw [show f' x 0 = f x 0 from off x 0 fun _ _ h0 _ => h0 rfl]; exact g1 x
  · rw [off _ _ fun fx _ _ _ => ff (hn x ha) fx]; exact g2 x n ha
  · rw [off _ _ fun _ hp _ _ => hp hx.2]; exact g3 x n hx hn0
  · rw [off _ _ fun fx _ _ _ => ff hx.1 fx]; exact g4 x n hx hn0 hs ho
  · rw [off _ _ fun fx _ _ _ => ff hx.1 fx]; exact g5 x n hx hn0 hs
  · rw [off _ _ fun _ _ _ o => ho (o hx)]; exact g6 x n fx hx hn0 ho

end Mathri.Rootn
