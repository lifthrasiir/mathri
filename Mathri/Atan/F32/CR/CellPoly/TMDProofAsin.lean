/-
The statement of the axiom `Mathri.TMD.asinf_cell`, proved in the kernel (`asinf_cell_proved`):
every finite binary32 `x` with `2^-12 ≤ x < 1` is checked directly (`CertAsin.cells`: listed in
`Mathri.TMD.asinfCellNear`, in its cell, or near a flagged lane, with the margin), or kept from the
points of the 25-bit grid by the lanes of `Mathri.Atan.F32.CR.CellPoly.CertAsin` (`cell_lanes`).

The default build keeps the axiom. The optional target `MathriTMD` builds this module and checks it
against the axiom.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.TMD
import Mathri.Atan.F32.CR.CellPoly.TMDNearAsin
import Mathri.Atan.F32.CR.CellPoly.CellTrigReal
import Mathri.F32.Cmp
import Mathri.F32.Hard
import Mathri.F32.Sign
import Mathri.Log.F32.CR.TMDCell
import Mathri.Log.F32.CR.TMDMid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open Mathri.Log.F32.CR (wordQ wordOK val_wordOK word_of_val word_of_near)

namespace Mathri.Atan.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- An input checked directly: `arcsin x` lies in the cell `c.n`, with the margin when `c.mg`. -/
private theorem cell_word (x : Binary32) {c : SCell} (hc : c ∈ CertAsin.cells)
    (hw : c.w = ExecFloat.Binary.toNatBits x) :
    g25 c.n < arcsin (val x) ∧ arcsin (val x) < g25 (c.n + 1) ∧
      (c.mg = true → g25 c.n < arcsin (val x) - 1 / 2 ^ 49 * arcsin (val x) ∧
        arcsin (val x) + 1 / 2 ^ 49 * arcsin (val x) < g25 (c.n + 1)) := by
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by rw [hw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact scellOK_sound (List.all_eq_true.1 CertAsin.cells_ok c hc)

/-- A word at or below `c` holds at most `wordAbs32 c`. -/
private theorem val_le_word {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (hw : ExecFloat.Binary.toNatBits x ≤ c) (hw2 : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    val x ≤ wordAbs32 c := by
  have hs := (val_word_sign x hx).1 hw2
  have h := word_cmp32 hx hc
  rw [Nat.mod_eq_of_lt hw2, abs_of_nonneg hs] at h
  rcases Nat.lt_or_eq_of_le hw with h' | h'
  · exact (h.1 h').le
  · exact (h.2.1 h').le

/-- `arcsin x ≤ π/2 - 2^-12` for `x ≤ 1 - 2^-24`, since `cos 2^-12 ≥ 1 - 2^-25`. -/
private theorem arcsin_le_top {x : ℝ} (hx : x ≤ 1 - 1 / 2 ^ 24) : arcsin x ≤ π / 2 - 1 / 2 ^ 12 := by
  have hc := one_sub_sq_div_two_le_cos (x := 1 / 2 ^ 12)
  have hpi := pi_gt_d2
  rw [← sin_pi_div_two_sub] at hc
  have hs : x ≤ sin (π / 2 - 1 / 2 ^ 12) := by norm_num at hc ⊢; linarith only [hc, hx]
  calc arcsin x ≤ arcsin (sin (π / 2 - 1 / 2 ^ 12)) := arcsin_le_arcsin hs
    _ = _ := arcsin_sin (by linarith only [hpi]) (by linarith only)

/-- Every input that is not checked directly. -/
private theorem lane_word (x : Binary32) (hx : Fin32 x) (h1 : 1 / 2 ^ 12 ≤ val x) (h2 : val x < 1)
    (hl : CertAsin.listed (ExecFloat.Binary.toNatBits x) = false) :
    ∃ n : ℕ, g25 n < arcsin (val x) - asinfCellB (val x) ∧
      arcsin (val x) + asinfCellB (val x) < g25 (n + 1) := by
  have hy0 : 0 ≤ val x := le_trans (by positivity) h1
  have hS : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega)
    linarith only [this, h1]
  have hw1 : ExecFloat.Binary.toNatBits x ≤ 0x3f7fffff := by
    by_contra hc
    have h := (word_cmp32 hx (c := 0x3f800000) (by norm_num))
    rw [Nat.mod_eq_of_lt hS, abs_of_nonneg hy0] at h
    have hv : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num
    rcases Nat.lt_or_eq_of_le (show 0x3f800000 ≤ ExecFloat.Binary.toNatBits x by omega) with h' | h'
    · have := h.2.2 h'; linarith only [this, hv, h2]
    · have := h.2.1 h'.symm; linarith only [this, hv, h2]
  have hyhi := val_le_word hx (c := 0x3f7fffff) (by norm_num) hw1 hS
  have hw : wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold wordAbs32; norm_num
  rw [hw] at hyhi
  unfold asinfCellB
  refine cell_lanes (onGrid_val hx) hy0 (by linarith only [hyhi]) ?_ (arcsin_le_top hyhi) ?_
  · have hst := sin_le (arcsin_nonneg.2 hy0)
    rw [sin_arcsin (by linarith only [hy0]) (by linarith only [hyhi])] at hst
    linarith only [h1, hst]
  · intro N E dd hv hN2 hN1
    rw [← word_of_near x hx (by linarith only [h1]) hv hN2 hN1]
    exact hl

end Mathri.Atan.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.Atan.F32.CR.CellPoly Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The statement of the axiom `asinf_cell`, proved**, with no axiom beyond Lean's. -/
theorem asinf_cell_proved : AsinfCell asinfCellNear := by
  intro x hx h1 h2
  split
  · rename_i n hn
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1
      (List.all_eq_true.1 CertAsin.cells_cover _ (lookup_mem hn))
    simp only [Bool.and_eq_true, beq_iff_eq] at hcw
    obtain ⟨hcw, rfl⟩ := hcw
    exact (cell_word x hc hcw).imp_right And.left
  · rename_i hn
    by_cases hm : CertAsin.mlisted (ExecFloat.Binary.toNatBits x) = true
    · obtain ⟨c, hc, hcm⟩ := List.any_eq_true.1 hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcm
      exact ⟨c.n, (cell_word x hc hcm.2).2.2 hcm.1⟩
    · refine lane_word x hx h1 h2 ?_
      unfold CertAsin.listed
      rw [hn, Bool.eq_false_iff.2 hm]; rfl

end Mathri.TMD
