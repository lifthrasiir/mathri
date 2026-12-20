/-
The exceptions of a binary32 function of both signs in a CellPoly program (docs/cellpoly.md): a
binary64 `z` of the sign of the input whose magnitude lies strictly inside a cell of the 25-bit grid
(`cpInCellS`), and what that means (`cpInCellS_spec`). Shared by `exp10m1f` and `erff`.
-/
module

public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.CellPoly

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A binary64 of the sign `neg` whose magnitude lies strictly inside the cell `n` of the 25-bit
grid, at most the largest binary32: the exceptions of a function of both signs. -/
def cpInCellS (neg : Bool) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q => (decide (q < 0) == neg) && decide (g25Q n < |q|) && decide (|q| < g25Q (n + 1)) &&
      decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

theorem cpInCellS_spec {neg : Bool} {n : ℕ} {z : Binary64} (h : cpInCellS neg n z = true) :
    Fin64 z ∧ (val z < 0 ↔ neg = true) ∧ F32.g25 n < |val z| ∧ |val z| < F32.g25 (n + 1) ∧
      |val z| ≤ F32.maxR := by
  unfold cpInCellS at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    refine ⟨hf, ?_, ?_, ?_, ?_⟩
    · rw [hv, ← h0]; simp
    · rw [hv, ← g25Q_eq]; exact_mod_cast h1
    · rw [hv, ← g25Q_eq]; exact_mod_cast h2
    · rw [hv, F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

end Mathri.CellPoly
