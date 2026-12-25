/-
Rounding in any direction is within one ulp: `roundAt_err_ulp`, and so a result that rounds a real of
`|v| ≤ 4` in some direction (`IsRound`) is a finite binary32 within one ulp of it (`IsRound.err_ulp`).
A program correctly rounded in every mode is therefore faithful (`p0`) in every mode.
-/
module

public import Mathri.F32.Directed
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- Rounding to binary32 in any direction is within one ulp. -/
theorem roundAt_err_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

/-- The ulp of a nonzero real below `2^(E+1)`, in the normal range. -/
theorem ulp_le_pow {v : ℝ} {E : ℤ} (hv0 : v ≠ 0) (hv : |v| < 2 ^ (E + 1)) (hE : -126 ≤ E) :
    ulp v ≤ 2 ^ (E - 23) := by
  unfold ulp Model.ulpAt
  rw [ulp.of_ne_zero _ _ _ hv0]
  unfold cexp Model.fexpOf fltExp
  have hM : magnitude binaryRadix v ≤ E + 1 :=
    magnitude_le_of_abs_lt_bpow binaryRadix v (E + 1) hv0 (by rw [bpow_two]; exact hv)
  set M := magnitude binaryRadix v
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
  push_cast
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The ulp of a nonzero real of `|v| ≤ 4` is at most `2^-21`. -/
theorem ulp_le_of_le_four {v : ℝ} (hv0 : v ≠ 0) (hv : |v| ≤ 4) : ulp v ≤ 2 ^ (-21 : ℤ) := by
  unfold ulp Model.ulpAt
  rw [ulp.of_ne_zero _ _ _ hv0]
  unfold cexp Model.fexpOf fltExp
  have hM : magnitude binaryRadix v ≤ 3 := magnitude_le_of_abs_lt_bpow binaryRadix v 3 hv0 (by
    simp only [bpow, binaryRadix, Radix.toReal]; push_cast; linarith)
  set M := magnitude binaryRadix v
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
  push_cast
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- A rounding in any direction of a real of `|v| ≤ 4` is a finite binary32 within one ulp. -/
theorem IsRound.err_ulp {m : Mode} {v : ℝ} {y : Binary32} (h : IsRound m v y) (hv : |v| ≤ 4) :
    Fin32 y ∧ |val y - v| ≤ ulp v := by
  have he := roundAt_err_ulp m v
  have hmax : (4 + 1 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  by_cases hv0 : v = 0
  · subst hv0
    have hz : Model.roundAt fmt (0 : ℝ) m = 0 :=
      Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
        by norm_num⟩) _
    have hr : |Model.roundAt fmt (0 : ℝ) m| ≤ maxR := by
      rw [hz, abs_zero]; linarith
    unfold IsRound at h
    simp only [hr, ↓reduceIte] at h
    obtain ⟨hf, hy, -⟩ := h
    obtain ⟨c, -, hu, -, -⟩ := ulp_spec (0 : ℝ)
    refine ⟨hf, ?_⟩
    rw [hy, hz, hu, sub_zero, abs_zero]; exact (two_zpow_pos c).le
  have hu := ulp_le_of_le_four hv0 hv
  have hr : |Model.roundAt fmt v m| ≤ maxR := by
    have : |Model.roundAt fmt v m| ≤ |v| + ulp v := by
      have := abs_sub_abs_le_abs_sub (Model.roundAt fmt v m) v; linarith
    have h21 : (2 : ℝ) ^ (-21 : ℤ) ≤ 1 := by norm_num
    linarith
  unfold IsRound at h
  simp only [hr, ↓reduceIte] at h
  obtain ⟨hf, hy, -⟩ := h
  exact ⟨hf, by rw [hy]; exact he⟩

end Mathri.F32
