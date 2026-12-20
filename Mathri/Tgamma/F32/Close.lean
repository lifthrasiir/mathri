/-
From a rounding in any mode (`Mathri.F32.IsRound`) to the binary32 `tgamma`'s `pN` promise
(`Mathri.Tgamma.TgammaSpec32`): within an ulp up to the largest finite binary32, an overflow
(`Mathri.Tgamma.Ovf`) past it.
-/
module

public import Mathri.Tgamma.Spec
import Mathri.F32.RoundUlp
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem maxR_pos : 0 < maxR := by rw [maxR, posMax_eq]; norm_num

private theorem rmax (m : Mode) : Model.roundAt fmt maxR m = maxR := by
  rw [maxR, posMax_eq]
  exact Model.roundAt_of_genericFormat fmt
    ((onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) m

private theorem rnmax (m : Mode) : Model.roundAt fmt (-maxR) m = -maxR := by
  rw [maxR, posMax_eq]
  exact Model.roundAt_of_genericFormat fmt
    ((onGrid_iff _).2 ⟨-16777215, 104, by norm_num, by norm_num, by push_cast⟩) m

/-- **A rounding in any mode** is within an ulp up to the largest finite binary32, and an overflow
past it. -/
theorem isRound_close (m : Mode) {v : ℝ} {y : Binary32} (h : IsRound m v y) :
    (|v| ≤ maxR → Fin32 y ∧ |val y - v| ≤ 2 ^ (0 : ℤ) * ulp v) ∧ (maxR < |v| → Ovf v y) := by
  have hm := maxR_pos
  constructor
  · intro hv
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    have r1 : Model.roundAt fmt v m ≤ maxR := rmax m ▸ Model.roundAt_mono fmt h2 m
    have r2 : -maxR ≤ Model.roundAt fmt v m := rnmax m ▸ Model.roundAt_mono fmt h1 m
    unfold IsRound at h
    rw [ite_eq_left (abs_le.2 ⟨r2, r1⟩)] at h
    obtain ⟨f, e, -⟩ := h
    exact ⟨f, by rw [e, zpow_zero, one_mul]; exact roundAt_err_ulp m v⟩
  · intro hv
    unfold Ovf
    rcases le_or_gt v 0 with hn | hp
    · rw [abs_of_nonpos hn] at hv
      have r : Model.roundAt fmt v m ≤ -maxR :=
        rnmax m ▸ Model.roundAt_mono fmt (by linarith only [hv]) m
      rw [ite_eq_right (by linarith only [hn])]
      unfold IsRound at h
      split_ifs at h with c1 c2 c3 <;> first
        | exact Or.inl h | exact Or.inr h
        | (exfalso; linarith only [c2, r, hm])
        | (right; refine ⟨h.1, ?_⟩; rw [h.2.1]; have := abs_le.1 c1
           linarith only [this.1, this.2, r])
    · rw [abs_of_pos hp] at hv
      have r : maxR ≤ Model.roundAt fmt v m := rmax m ▸ Model.roundAt_mono fmt hv.le m
      rw [ite_eq_left hp]
      unfold IsRound at h
      split_ifs at h with c1 c2 c3 <;> first
        | exact Or.inl h | exact Or.inr h
        | (exfalso; linarith only [c2, r, hm])
        | (right; refine ⟨h.1, ?_⟩; rw [h.2.1]; have := abs_le.1 c1
           linarith only [this.1, this.2, r])

end Mathri.Tgamma
