/-
The special values of `pow`, `powr` and `pown` (`Mathri.Pow.PowEnds`, `PowrEnds`, `PownEnds`), for any
format, carry over from a program to one that differs from it only on finite `x > 0`, `x ≠ 1`, and
finite `y ≠ 0` (`n ≠ 0`): a fast path meets no special value.
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Pow

variable {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B} {K : PWords}

theorem PowEnds.patch {f f' : B → B → B} (h : PowEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false) (h1 : bits (ofW K.one) = K.one)
    (H : ∀ x y, f' x y = f x y ∨
      (fin x = true ∧ 0 < v x ∧ bits x ≠ K.one ∧ fin y = true ∧ v y ≠ 0)) :
    PowEnds nan fin v bits ofW K f' := by
  have off : ∀ x y, (fin x = true → 0 < v x → bits x ≠ K.one → fin y = true → v y ≠ 0 → False) →
      f' x y = f x y := fun x y g => (H x y).resolve_right fun ⟨a, b, c, d, e⟩ => g a b c d e
  dsimp only [PowEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have nf : ∀ {x}, nan x = true → fin x = true → False := fun a b => by rw [hn _ a] at b; cases b
  have ff : ∀ {x}, fin x = false → fin x = true → False := fun a b => by rw [a] at b; cases b
  refine ⟨fun x y hy => ?_, fun y => ?_, fun x y hn hy hx => ?_, fun x y hx hny hy => ?_,
    fun x y hy hfx hx0 => ?_, fun x y hx hny hy => ?_, fun x y hfx hx hfy hy => ?_⟩
  · rw [off _ _ fun _ _ _ _ h0 => h0 hy.2]; exact g1 x y hy
  · rw [off _ _ fun _ _ h _ _ => h h1]; exact g2 y
  · rw [off _ _ fun fx _ _ fy _ => hn.elim (nf · fx) (nf · fy)]; exact g3 x y hn hy hx
  · rw [off _ _ fun _ hp _ _ _ => hp.ne' hx.2]; exact g4 x y hx hny hy
  · rw [off _ _ fun _ _ _ fy _ => ff hy.1 fy]; exact g5 x y hy hfx hx0
  · rw [off _ _ fun fx _ _ _ _ => ff hx.1 fx]; exact g6 x y hx hny hy
  · rw [off _ _ fun _ hp _ _ _ => lt_asymm hp hx]; exact g7 x y hfx hx hfy hy

theorem PowrEnds.patch {f f' : B → B → B} (h : PowrEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false) (h1 : bits (ofW K.one) = K.one)
    (H : ∀ x y, f' x y = f x y ∨
      (fin x = true ∧ 0 < v x ∧ bits x ≠ K.one ∧ fin y = true ∧ v y ≠ 0)) :
    PowrEnds nan fin v bits ofW K f' := by
  have off : ∀ x y, (fin x = true → 0 < v x → bits x ≠ K.one → fin y = true → v y ≠ 0 → False) →
      f' x y = f x y := fun x y g => (H x y).resolve_right fun ⟨a, b, c, d, e⟩ => g a b c d e
  dsimp only [PowrEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
  have nf : ∀ {x}, nan x = true → fin x = true → False := fun a b => by rw [hn _ a] at b; cases b
  have ff : ∀ {x}, fin x = false → fin x = true → False := fun a b => by rw [a] at b; cases b
  refine ⟨fun x y hn => ?_, fun x y hny hx => ?_, fun x y hx hy => ?_, fun x y hfx hx hy => ?_,
    fun x y hx hny hy => ?_, fun x y hx hs hny hy => ?_, fun y hy => ?_, fun y hfy => ?_,
    fun x y hy hfx hx hx1 => ?_⟩
  · rw [off _ _ fun fx _ _ fy _ => hn.elim (nf · fx) (nf · fy)]; exact g1 x y hn
  · rw [off _ _ fun fx hp _ _ _ => hx.elim (fun h => lt_asymm hp h.2) (fun h => ff h.1.1 fx)]
    exact g2 x y hny hx
  · rw [off _ _ fun _ _ _ _ h0 => h0 hy.2]; exact g3 x y hx hy
  · rw [off _ _ fun _ _ _ _ h0 => h0 hy.2]; exact g4 x y hfx hx hy
  · rw [off _ _ fun _ hp _ _ _ => hp.ne' hx.2]; exact g5 x y hx hny hy
  · rw [off _ _ fun fx _ _ _ _ => ff hx.1 fx]; exact g6 x y hx hs hny hy
  · rw [off _ _ fun _ _ h _ _ => h h1]; exact g7 y hy
  · rw [off _ _ fun _ _ h _ _ => h h1]; exact g8 y hfy
  · rw [off _ _ fun _ _ _ fy _ => ff hy.1 fy]; exact g9 x y hy hfx hx hx1

theorem PownEnds.patch {f f' : B → BitVec 64 → B} (h : PownEnds nan fin v bits ofW K f)
    (hn : ∀ x, nan x = true → fin x = false)
    (H : ∀ x n, f' x n = f x n ∨ (fin x = true ∧ 0 < v x ∧ n ≠ 0#64)) :
    PownEnds nan fin v bits ofW K f' := by
  have off : ∀ x n, (fin x = true → 0 < v x → n ≠ 0#64 → False) → f' x n = f x n :=
    fun x n g => (H x n).resolve_right fun ⟨a, b, c⟩ => g a b c
  dsimp only [PownEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨fun x => ?_, fun x n ha hn0 => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 => ?_⟩
  · rw [show f' x 0 = f x 0 from off x 0 fun _ _ h0 => h0 rfl]; exact g1 x
  · rw [off _ _ fun fx _ _ => by rw [hn x ha] at fx; cases fx]; exact g2 x n ha hn0
  · rw [off _ _ fun _ hp _ => hp.ne' hx.2]; exact g3 x n hx hn0
  · rw [off _ _ fun fx _ _ => by rw [hx.1] at fx; cases fx]; exact g4 x n hx hn0

end Mathri.Pow
