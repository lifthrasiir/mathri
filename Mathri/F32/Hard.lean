/-
What the table-maker's-dilemma proofs share: an entry found by `List.lookup` in a list of hard
cases is in it (`lookup_mem`), and a value within `B` of `a` rounds to binary32 as `a` when
`a - B` and `a + B` round alike (`round_eq_of_tmd32`).
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- An entry found by `List.lookup` is in the list. -/
theorem lookup_mem {α β : Type _} [BEq α] [LawfulBEq α] {hard : List (α × β)} {w : α} {y : β}
    (h : hard.lookup w = some y) : (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have : (w == a) = false := by simpa using hw
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **A value near `a` rounds as `a`** when `a ± B` round alike. -/
theorem round_eq_of_tmd32 {a B v : ℝ} (hB : 0 ≤ B)
    (h : Model.roundAt fmt (a - B) = Model.roundAt fmt (a + B)) (hv : |v - a| ≤ B) :
    Model.roundAt fmt v = Model.roundAt fmt a := by
  have h1 := Model.roundAt_mono fmt (show a - B ≤ v by linarith only [(abs_le.1 hv).1])
  have h2 := Model.roundAt_mono fmt (show v ≤ a + B by linarith only [(abs_le.1 hv).2])
  have h3 := Model.roundAt_mono fmt (show a - B ≤ a by linarith only [hB])
  have h4 := Model.roundAt_mono fmt (show a ≤ a + B by linarith only [hB])
  rw [h] at h1 h3
  linarith only [h1, h2, h3, h4]


end Mathri.F32
