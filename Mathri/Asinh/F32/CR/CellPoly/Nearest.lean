/-
Round-to-nearest: a function that rounds `asinh`, `acosh` or `atanh` in `.nearest` on its
domain (`AsinhSpec32RM .nearest` and the like) keeps the family's promise `.cr`
(`AsinhSpec32CR` and the like): the values stay below `2^127` in magnitude, so their roundings are
finite, and the zeros of the odd functions keep `x`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Spec
import Mathri.F32.Grid
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A rounding in `.nearest` of a `v` with `|v| ≤ 2^127` is finite. -/
private theorem cp_rn {v : ℝ} {y : Binary32} (hr : F32.IsRound .nearest v y) (hv : |v| ≤ 2 ^ 127) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v .nearest := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have gB : Model.roundAt F32.fmt ((2 : ℝ) ^ 127) .nearest = 2 ^ 127 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 127, by norm_num, by norm_num, by norm_num⟩) _
  have gmB : Model.roundAt F32.fmt (-(2 : ℝ) ^ 127) .nearest = -2 ^ 127 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-1, 127, by norm_num, by norm_num, by norm_num⟩) _
  have u := gB ▸ Model.roundAt_mono F32.fmt h2 .nearest
  have l := gmB ▸ Model.roundAt_mono F32.fmt h1 .nearest
  have hM : (2 : ℝ) ^ 127 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound at hr
  rw [ite_eq_left (abs_le.2 ⟨by linarith only [l, hM], by linarith only [u, hM]⟩)] at hr
  exact ⟨hr.1, hr.2.1⟩

private theorem g0 : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _

private theorem lt128 {x : Binary32} (hx : F32.Fin32 x) : |F32.val x| < 2 ^ 128 := by
  have h1 := F32.abs_val_le_max hx
  have h2 : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  linarith only [h1, h2]

/-- **asinh**, round-to-nearest. -/
theorem asinhSpec32CR_of_RM {f : Binary32 → Binary32} (h : AsinhSpec32RM .nearest f) :
    AsinhSpec32CR f := by
  obtain ⟨hr, hends⟩ := h
  refine ⟨fun x hx => ?_, hends⟩
  by_cases h0 : F32.val x = 0
  · rw [hends.2.2.2 x hx h0, h0, Real.arsinh_zero]
    exact ⟨hx, g0.symm⟩
  · refine cp_rn (hr x hx h0) ?_
    have hb := cp_arsinh_le (lt128 hx)
    rcases le_or_gt 0 (F32.val x) with hp | hn
    · rw [abs_of_nonneg hp] at hb
      rw [abs_of_nonneg (Real.arsinh_nonneg_iff.2 hp)]; exact hb
    · rw [abs_of_neg hn, Real.arsinh_neg] at hb
      rw [abs_of_neg (Real.arsinh_neg_iff.2 hn)]
      linarith only [hb]

/-- **acosh**, round-to-nearest. -/
theorem acoshSpec32CR_of_RM {f : Binary32 → Binary32} (h : AcoshSpec32RM .nearest f) :
    AcoshSpec32CR f := by
  obtain ⟨hr, hends⟩ := h
  refine ⟨fun x hx hx1 => cp_rn (hr x hx hx1) ?_, hends⟩
  have := lt128 hx
  rw [abs_of_nonneg (Real.arcosh_nonneg hx1)]
  exact cp_arcosh_le hx1 (by linarith only [this, le_abs_self (F32.val x)])

/-- **atanh**, round-to-nearest. -/
theorem atanhSpec32CR_of_RM {f : Binary32 → Binary32} (h : AtanhSpec32RM .nearest f) :
    AtanhSpec32CR f := by
  obtain ⟨hr, hends⟩ := h
  refine ⟨fun x hx hx1 => ?_, hends⟩
  by_cases h0 : F32.val x = 0
  · rw [hends.2.2.2.2 x hx h0, h0, Real.artanh_zero]
    exact ⟨hx, g0.symm⟩
  · refine cp_rn (hr x hx hx1 h0) ?_
    have hle : |F32.val x| ≤ 1 - 1 / 2 ^ 24 := by
      have hm := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
      have w1m : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
      have w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
      have hm1 := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
      rw [w1m] at hm
      rw [w1] at hm1
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f7fffff with h' | h'
      · exact (hm.1 h').le
      · rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h'' | h''
        · exact (hm.2.1 (by omega)).le
        · rcases Nat.lt_or_ge 0x3f800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with k | k
          · have := hm1.2.2 k; linarith only [this, hx1]
          · have := hm1.2.1 (by omega); linarith only [this, hx1]
    have hb := cp_artanh_le (abs_nonneg _) hle
    rcases le_or_gt 0 (F32.val x) with hp | hn
    · rw [abs_of_nonneg hp] at hb
      rw [abs_of_nonneg (Real.artanh_nonneg hp)]; exact hb
    · rw [abs_of_neg hn, artanh_odd] at hb
      rw [abs_of_nonpos (Real.artanh_nonpos hn.le)]
      linarith only [hb]

end Mathri.Asinh
