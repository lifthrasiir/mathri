/-
A binary64 value within `2^-26·|v| + 2^-25·D` of a real `v`, rounded once to binary32, keeps `CondClose` with `N = 0`
(`rnd_cond`).
-/
module

public import Mathri.Promise.Cond
public import Mathri.F64.Cvt
import Mathri.F32.Neg
import Mathri.Pow.F32.ClampFns
import Mathri.F32.EFT
import Mathri.F32.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem ulp_nonneg (v : ℝ) : 0 ≤ F32.ulp v := (mul_nonneg (by positivity) (abs_nonneg v)).trans (F32.ulp_ge v)

private theorem ulpn (v : ℝ) : F32.ulp (-v) = F32.ulp v := (Model.ulpAt_mono _ (abs_neg v).le).antisymm (Model.ulpAt_mono _ (abs_neg v).ge)

/-- Rounding `z`, `e` from `v`, is within `ulp v/2 + 2e` of `v`. -/
private theorem two_err (z v : ℝ) : |Model.roundAt F32.fmt z - v| ≤ F32.ulp v / 2 + 2 * |z - v| := by
  have a := F32.round_nearest (F32.onGrid_roundAt v) z
  have b : |Model.roundAt F32.fmt v - v| ≤ F32.ulp v / 2 := Model.abs_roundAt_sub_le F32.fmt v
  have c := abs_sub_le (Model.roundAt F32.fmt z) z v
  have d := abs_sub_le (Model.roundAt F32.fmt v) v z
  rw [abs_sub_comm v z] at d
  linarith only [a, b, c, d]

private theorem cond_pos {y : Binary64} {v D : ℝ} (fy : Fin64 y) (h0 : 0 ≤ val y) (D0 : 0 ≤ D)
    (h : |val y - v| ≤ 1 / 2 ^ 26 * |v| + 1 / 2 ^ 25 * D) : F32.CondClose (rndF y) v D 0 := by
  have u := F32.ulp_ge v
  have e1 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [e1] at u
  unfold F32.CondClose
  rw [zpow_zero, one_mul, e1]
  rcases lt_or_ge (val y) 340282356779733661637539395458142568448 with c | c
  · obtain ⟨f, e⟩ := rnd_spec_ovf fy h0 c
    refine .inl ⟨f, ?_⟩
    rw [e]
    have := two_err (val y) v
    norm_num at u h this ⊢
    linarith only [u, h, this]
  · refine .inr (.inl ⟨rnd_inf fy c, ?_⟩)
    have a := (abs_le.1 h).2
    rcases le_total 0 v with v0 | v0
    · rw [abs_of_nonneg v0] at a u
      norm_num at u a ⊢
      linarith only [u, a, c, D0]
    · rw [abs_of_nonpos v0] at a u
      norm_num at u a ⊢
      linarith only [u, a, c, D0, v0]

private theorem nn (x : Binary32) : - -x = x := by
  apply ExecFloat.Binary.toModel_inj.1
  rw [ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg, Model.neg_neg]

/-- **One rounding.** -/
theorem rnd_cond {y : Binary64} {v D : ℝ} (fy : Fin64 y) (D0 : 0 ≤ D)
    (h : |val y - v| ≤ 1 / 2 ^ 26 * |v| + 1 / 2 ^ 25 * D) : F32.CondClose (rndF y) v D 0 := by
  rcases le_total 0 (val y) with s | s
  · exact cond_pos fy s D0 h
  · have t := cond_pos (y := -y) (v := -v) (neg_fin fy) (by rw [val_neg fy]; linarith only [s]) D0 (by
      rw [val_neg fy, abs_neg, show -val y - -v = -(val y - v) by ring, abs_neg]; exact h)
    rw [Mathri.F32.rndF_neg fy] at t
    unfold F32.CondClose at t ⊢
    rw [ulpn] at t
    rcases t with ⟨f, e⟩ | ⟨f, e⟩ | ⟨f, e⟩
    · have f' : F32.Fin32 (rndF y) := nn (rndF y) ▸ F32.neg_fin f
      refine .inl ⟨f', ?_⟩
      rw [F32.val_neg f', show -F32.val (rndF y) - -v = -(F32.val (rndF y) - v) by ring, abs_neg] at e; exact e
    · refine .inr (.inr ⟨?_, e⟩)
      rw [← nn (rndF y), f]; decide +kernel
    · refine .inr (.inl ⟨?_, by rw [neg_neg] at e; exact e⟩)
      rw [← nn (rndF y), f]; decide +kernel

end Mathri.F64
