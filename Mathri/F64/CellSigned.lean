/-
The cells of the 54-bit grid for signed values (`Mathri/F64/Cell.lean`): two reals of the same
sign whose magnitudes lie strictly inside one cell round alike in every mode
(`roundAt_eq_of_cell_signed`), so a binary64 that is the rounding of one is the rounding of the
other (`isRound_of_cell`).
-/
module

public import Mathri.F64.Cell
public import Mathri.F64.Directed
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq

private theorem g54_pos {k : ℕ} (hk : 1 ≤ k) : 0 < g54 k := by
  unfold g54
  split_ifs
  · have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  · positivity

private theorem g54_nonneg (k : ℕ) : 0 ≤ g54 k := by
  unfold g54; split_ifs <;> positivity

/-- **Two reals of one sign, their magnitudes strictly inside one cell, round alike** in every
mode. -/
theorem roundAt_eq_of_cell_signed (m : Model.IEEERoundingMode) (n : ℕ) {a b : ℝ}
    (hs : a < 0 ↔ b < 0) (ha1 : g54 n < |a|) (ha2 : |a| < g54 (n + 1)) (hb1 : g54 n < |b|)
    (hb2 : |b| < g54 (n + 1)) :
    Model.roundAt fmt a m = Model.roundAt fmt b m := by
  have h0 := g54_nonneg n
  by_cases ha : a < 0
  · have hb := hs.1 ha
    rw [abs_of_neg ha] at ha1 ha2
    rw [abs_of_neg hb] at hb1 hb2
    have ea := Model.roundAt_neg fmt (-a) m
    have eb := Model.roundAt_neg fmt (-b) m
    rw [neg_neg] at ea eb
    rw [ea, eb, roundAt_eq_of_cell m.negate n ha1 ha2 hb1 hb2]
  · have hb : ¬ b < 0 := fun h => ha (hs.2 h)
    rw [abs_of_nonneg (not_lt.1 ha)] at ha1 ha2
    rw [abs_of_nonneg (not_lt.1 hb)] at hb1 hb2
    exact roundAt_eq_of_cell m n ha1 ha2 hb1 hb2

/-- A real strictly inside a cell past the first two points does not round to zero. -/
theorem roundAt_ne_zero_of_cell (m : Model.IEEERoundingMode) {n : ℕ} (hn : 2 ≤ n) {z : ℝ}
    (h1 : g54 n < |z|) (h2 : |z| < g54 (n + 1)) : Model.roundAt fmt z m ≠ 0 := by
  have hp : ∀ m', 0 < g54 (cellSel m' n) := fun m' => g54_pos (by cases m' <;> simp [cellSel] <;> omega)
  by_cases hz : z < 0
  · rw [abs_of_neg hz] at h1 h2
    have e := Model.roundAt_neg fmt (-z) m
    rw [neg_neg] at e
    rw [e, roundAt_cell m.negate n h1 h2, neg_ne_zero]
    exact (hp _).ne'
  · rw [abs_of_nonneg (not_lt.1 hz)] at h1 h2
    rw [roundAt_cell m n h1 h2]
    exact (hp _).ne'

/-- **A binary64 rounding of a point of a cell is the rounding of every real of the cell**: if
`y` is finite and `val y` is the rounding of `z` in the mode `m`, and `v` has the sign of `z`,
with both magnitudes strictly inside the cell `n` (`n ≥ 2`: past zero), then `y` is the rounding
of `v` in `m`. -/
theorem isRound_of_cell (m : Model.IEEERoundingMode) {n : ℕ} (hn : 2 ≤ n) {y : Binary64}
    (hy : Fin64 y) {z v : ℝ} (hyz : val y = Model.roundAt fmt z m) (hs : z < 0 ↔ v < 0)
    (hz1 : g54 n < |z|) (hz2 : |z| < g54 (n + 1)) (hv1 : g54 n < |v|) (hv2 : |v| < g54 (n + 1)) :
    IsRound m v y := by
  have heq := roundAt_eq_of_cell_signed m n hs hz1 hz2 hv1 hv2
  have hne := roundAt_ne_zero_of_cell m hn hv1 hv2
  have hmax : |Model.roundAt fmt v m| ≤ maxR := by
    rw [← heq, ← hyz]; exact abs_val_le_max hy
  unfold IsRound
  simp only [hmax, ↓reduceIte]
  exact ⟨hy, by rw [hyz, heq], fun h => absurd h hne⟩

end Mathri.F64
