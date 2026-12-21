/-
A binary64 `z` that stands for the real `T` in the binary32 rounding and interval programs of
`cbrtf` and `rsqrtf`: either strictly inside the cell of the 25-bit grid (values and midpoints)
that holds `T` (`CellOf`), or equal to `T`, which is then a binary32 value (`ExactAt`). Both give
the rounding of `T` in every mode (`CellOf.isRound`, `ExactAt.isRound`: `rnd(z)`) and the strict
enclosure of `T` by the ends of `z` (`Mathri.F32.tail2FM` inside a cell, `Mathri.F32.tail3FM` in
either case).
-/
module

public import Mathri.F32.EndsSelEx
public import Mathri.F32.CellNeg
public import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Cbrt.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64
open Mathri.IR (Mode)

/-- `z` is a nonzero finite binary32-range binary64 of the sign of `T`, and `z` and `T` lie
strictly inside one cell of the 25-bit grid. -/
def CellOf (T : ℝ) (z : Binary64) : Prop :=
  Fin64 z ∧ val z ≠ 0 ∧ (val z < 0 ↔ T < 0) ∧ |val z| ≤ Mathri.F32.maxR ∧
    ∃ n : ℕ, Mathri.F32.g25 n < |val z| ∧ |val z| < Mathri.F32.g25 (n + 1) ∧
      Mathri.F32.g25 n < |T| ∧ |T| < Mathri.F32.g25 (n + 1)

/-- `z` is `T`, a nonzero binary32 value. -/
def ExactAt (T : ℝ) (z : Binary64) : Prop :=
  Fin64 z ∧ val z = T ∧ T ≠ 0 ∧ |T| ≤ Mathri.F32.maxR ∧ Mathri.F32.OnGrid T

/-- **`rnd(z)` rounds `T`** when they lie in one cell. -/
theorem CellOf.isRound (m : Mode) {T : ℝ} {z : Binary64} (h : CellOf T z) :
    Mathri.F32.IsRound m T (rndM m z) := by
  obtain ⟨fz, h0, hs, hmax, n, h1, h2, h3, h4⟩ := h
  exact Mathri.F32.isRound_of_cell_signed m n fz h0 hs hmax h1 h2 h3 h4

/-- **`rnd(z)` rounds `T`** when `z = T`. -/
theorem ExactAt.isRound (m : Mode) {T : ℝ} {z : Binary64} (h : ExactAt T z) :
    Mathri.F32.IsRound m T (rndM m z) := by
  obtain ⟨fz, hz, hT0, hmax, -⟩ := h
  rcases lt_or_gt_of_ne hT0 with hn | hp
  · refine rndM_isRound_neg m fz (by rw [hz]; exact hn)
      (by rw [hz]; exact (abs_le.1 hmax).1) hn (by rw [hz])
  · exact rndM_isRound m fz (by rw [hz]; exact hp) (by rw [hz]; exact (le_abs_self _).trans hmax)
      hp (by rw [hz])

/-- **The ends of `z` strictly enclose `T`** inside a cell, by one comparison. -/
theorem CellOf.enclX2 (m : Mode) {T : ℝ} {z : Binary64} (h : CellOf T z)
    (hT : 2 ^ (-149 : ℤ) ≤ |T|) :
    Mathri.F32.EnclX (Mathri.F32.tail2FM m z).1 (Mathri.F32.tail2FM m z).2.1 T := by
  obtain ⟨fz, -, hs, hmax, n, h1, h2, h3, h4⟩ := h
  exact Mathri.F32.tail2M_enclX_cell_signed m fz hmax hT hs h1 h2 h3 h4

/-- The same by two comparisons. -/
theorem CellOf.enclX3 (m : Mode) {T : ℝ} {z : Binary64} (h : CellOf T z)
    (hT : 2 ^ (-149 : ℤ) ≤ |T|) :
    Mathri.F32.EnclX (Mathri.F32.tail3FM m z).1 (Mathri.F32.tail3FM m z).2.1 T := by
  obtain ⟨fz, -, hs, hmax, n, h1, h2, h3, h4⟩ := h
  rw [Mathri.F32.tail3FM_eq_max m fz hmax]
  exact Mathri.F32.tailM_enclX_cell_signed m fz hmax hT hs h1 h2 h3 h4

/-- **The ends of `z = T` are `[T, T]`.** -/
theorem ExactAt.enclX3 (m : Mode) {T : ℝ} {z : Binary64} (h : ExactAt T z) :
    Mathri.F32.EnclX (Mathri.F32.tail3FM m z).1 (Mathri.F32.tail3FM m z).2.1 T := by
  obtain ⟨fz, hz, -, hmax, hg⟩ := h
  have hmax' : |val z| ≤ Mathri.F32.maxR := by rw [hz]; exact hmax
  rw [Mathri.F32.tail3FM_eq_max m fz hmax']
  obtain ⟨hc, hcv⟩ := Mathri.F32.rndM_roundAt m fz hmax'
  have hg' : Mathri.F32.OnGrid (val z) := by rw [hz]; exact hg
  have he : Mathri.F32.val (rndM m z) = val z := by
    rw [hcv]; exact Model.roundAt_of_genericFormat Mathri.F32.fmt
      ((Mathri.F32.onGrid_iff _).2 hg') m
  have := Mathri.F32.tailM_exact m fz hc hcv hg'
    (by rw [he, sub_self, abs_zero]; positivity)
  rwa [hz] at this

end Mathri.Cbrt.F32
