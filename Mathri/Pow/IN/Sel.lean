/-
The special values of Annex F at both ends of the interval powers, in either format: a choice, at
each pair of arguments, between two functions that keep them keeps them too (`powEnds_sel`, …).
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Pow

section Ends
variable {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B} {K : PWords}

/-- `PowEnds` holds of a choice, at each pair, of two functions that keep it. -/
theorem powEnds_sel {f g₁ g₂ : B → B → B} (h₁ : PowEnds nan fin v bits ofW K g₁)
    (h₂ : PowEnds nan fin v bits ofW K g₂) (hs : ∀ x y, f x y = g₁ x y ∨ f x y = g₂ x y) :
    PowEnds nan fin v bits ofW K f := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h₂
  refine ⟨fun x y h => ?_, fun y => ?_, fun x y h h' h'' => ?_, fun x y h h' h'' => ?_,
    fun x y h h' h'' => ?_, fun x y h h' h'' => ?_, fun x y h h' h'' h''' => ?_⟩ <;>
  first
  | (rcases hs x y with e | e <;> rw [e])
  | (rcases hs (ofW K.one) y with e | e <;> rw [e])
  all_goals first
    | exact a1 x y h | exact b1 x y h | exact a2 y | exact b2 y | exact a3 x y h h' h''
    | exact b3 x y h h' h'' | exact a4 x y h h' h'' | exact b4 x y h h' h''
    | exact a5 x y h h' h'' | exact b5 x y h h' h'' | exact a6 x y h h' h'' | exact b6 x y h h' h''
    | exact a7 x y h h' h'' h''' | exact b7 x y h h' h'' h'''

theorem pownEnds_sel {f g₁ g₂ : B → BitVec 64 → B} (h₁ : PownEnds nan fin v bits ofW K g₁)
    (h₂ : PownEnds nan fin v bits ofW K g₂) (hs : ∀ x n, f x n = g₁ x n ∨ f x n = g₂ x n) :
    PownEnds nan fin v bits ofW K f := by
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  refine ⟨fun x => ?_, fun x n h h' => ?_, fun x n h h' => ?_, fun x n h h' => ?_⟩
  · rcases hs x 0 with e | e <;> rw [e]
    · exact a1 x
    · exact b1 x
  all_goals rcases hs x n with e | e <;> rw [e]
  · exact a2 x n h h'
  · exact b2 x n h h'
  · exact a3 x n h h'
  · exact b3 x n h h'
  · exact a4 x n h h'
  · exact b4 x n h h'

theorem powrEnds_sel {f g₁ g₂ : B → B → B} (h₁ : PowrEnds nan fin v bits ofW K g₁)
    (h₂ : PowrEnds nan fin v bits ofW K g₂) (hs : ∀ x y, f x y = g₁ x y ∨ f x y = g₂ x y) :
    PowrEnds nan fin v bits ofW K f := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h₂
  refine ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y h h' => ?_, fun x y h h' h'' => ?_,
    fun x y h h' h'' => ?_, fun x y h h' h'' h''' => ?_, fun y h => ?_, fun y h => ?_,
    fun x y h h' h'' h''' => ?_⟩
  all_goals first
    | (rcases hs x y with e | e <;> rw [e])
    | (rcases hs (ofW K.one) y with e | e <;> rw [e])
  all_goals first
    | exact a1 x y h | exact b1 x y h | exact a2 x y h h' | exact b2 x y h h'
    | exact a3 x y h h' | exact b3 x y h h' | exact a4 x y h h' h'' | exact b4 x y h h' h''
    | exact a5 x y h h' h'' | exact b5 x y h h' h'' | exact a6 x y h h' h'' h'''
    | exact b6 x y h h' h'' h''' | exact a7 y h | exact b7 y h | exact a8 y h | exact b8 y h
    | exact a9 x y h h' h'' h''' | exact b9 x y h h' h'' h'''

end Ends

end Mathri.Pow
