/-
The statement of the axiom `Mathri.TMD.asinf_tmd`, proved in the kernel (`asinf_tmd_proved`): every
binary32 `x` of `[0, 1]` is a hard case checked directly (`Mathri.Atan.F32.CR.Cells`), kept from
the midpoints of the output by the lanes of `Mathri.Atan.F32.CR.Cert` (`good_lanes`), one of the
small inputs up to `2^-12` (`good_small`), or `1`, with `arcsin 1 = π/2` (`good_one`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Atan.F32.CR.TMDNear
import Mathri.Atan.F32.CR.TMDSmall
import Mathri.F32.Cmp

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The hard cases, each checked directly. -/
theorem hard_word (x : Binary32) {y : ℕ}
    (hl : asinfHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (arcsin (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 Cells.asinHard_cover _ (lookup_mem hl)
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hm
  have hcw : c.w = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact hard_cell (List.all_eq_true.1 Cells.asinHard_ok c hc) (by rw [hcw]; exact hl)

/-- **`x = 1`**: `arcsin 1 = π/2` lies within `2^-25` of `13176795·2^-23`. -/
theorem good_one : Good 1 := by
  unfold Good atanfB
  rw [arcsin_one]
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hp : 0 < π / 2 := by linarith only [h1]
  rw [abs_of_pos hp]
  refine good_of_near (KB := 0) (by norm_num) (by norm_num; linarith only [h1])
    (by norm_num; linarith only [h2]) (by positivity) (by linarith only [hp]) (N := 13176795) ?_
  have hu : (2 : ℝ) ^ ulpE 0 = 1 / 2 ^ 23 := by
    rw [show ulpE 0 = -23 by unfold ulpE; norm_num]; norm_num
  intro z hz
  rw [hu, abs_lt]
  rcases hz with rfl | rfl <;> constructor <;> norm_num <;> linarith only [h1, h2]

/-- A word at or above `c` (normal, positive) holds at least `wordAbs32 c`. -/
theorem val_ge_word {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (hw : c ≤ ExecFloat.Binary.toNatBits x) (hw2 : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    wordAbs32 c ≤ val x := by
  have hs := (val_word_sign x hx).1 hw2
  have h := word_cmp32 hx hc
  rw [Nat.mod_eq_of_lt hw2, abs_of_nonneg hs] at h
  rcases Nat.lt_or_eq_of_le hw with h' | h'
  · exact (h.2.2 h').le
  · exact (h.2.1 h'.symm).ge

/-- A word at or below `c` holds at most `wordAbs32 c`. -/
theorem val_le_word {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (hw : ExecFloat.Binary.toNatBits x ≤ c) (hw2 : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    val x ≤ wordAbs32 c := by
  have hs := (val_word_sign x hx).1 hw2
  have h := word_cmp32 hx hc
  rw [Nat.mod_eq_of_lt hw2, abs_of_nonneg hs] at h
  rcases Nat.lt_or_eq_of_le hw with h' | h'
  · exact (h.1 h').le
  · exact (h.2.1 h').le

/-- `arcsin x ≤ π/2 - 2^-12` for `x ≤ 1 - 2^-24`, since `cos 2^-12 ≥ 1 - 2^-25`. -/
theorem arcsin_le_top {x : ℝ} (hx : x ≤ 1 - 1 / 2 ^ 24) : arcsin x ≤ π / 2 - 1 / 2 ^ 12 := by
  have hc := one_sub_sq_div_two_le_cos (x := 1 / 2 ^ 12)
  have hpi := pi_gt_d2
  rw [← sin_pi_div_two_sub] at hc
  have hs : x ≤ sin (π / 2 - 1 / 2 ^ 12) := by norm_num at hc ⊢; linarith only [hc, hx]
  calc arcsin x ≤ arcsin (sin (π / 2 - 1 / 2 ^ 12)) := arcsin_le_arcsin hs
    _ = _ := arcsin_sin (by linarith only [hpi]) (by linarith only)

/-- Every input of `asin` outside the hard cases. -/
theorem asin_good (x : Binary32) (hx : Fin32 x) (hdom : ExecFloat.Binary.toNatBits x < 0x3f800001)
    (hl : asinfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good (val x) := by
  by_cases hs : ExecFloat.Binary.toNatBits x ≤ 115 * 2 ^ 23
  · exact good_small x hx hs
  have hy0 := (val_word_sign x hx).1 (by omega)
  by_cases h1 : ExecFloat.Binary.toNatBits x = 0x3f800000
  · have h := (word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1
    rw [Nat.mod_eq_of_lt (by omega), abs_of_nonneg hy0] at h
    have hv1 : val x = 1 := by rw [h h1]; unfold wordAbs32; norm_num
    rw [hv1]; exact good_one
  have hylo := val_ge_word hx (c := 0x39800001) (by norm_num) (by omega) (by omega)
  have hw0 : wordAbs32 0x39800001 = (2 ^ 23 + 1) / 2 ^ 35 := by unfold wordAbs32; norm_num
  rw [hw0] at hylo
  have hyhi := val_le_word hx (c := 0x3f7fffff) (by norm_num) (by omega) (by omega)
  have hw1 : wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold wordAbs32; norm_num
  rw [hw1] at hyhi
  refine good_lanes (onGrid_val hx) hy0 (by linarith only [hyhi]) ?_ (arcsin_le_top hyhi) ?_
  · have hst := sin_le (arcsin_nonneg.2 hy0)
    rw [sin_arcsin (by linarith only [hy0]) (by linarith only [hyhi])] at hst
    norm_num at hylo ⊢; linarith only [hylo, hst]
  · intro N E dd hv hN2 hN1
    rw [← Mathri.Log.F32.CR.word_of_near x hx (by linarith only [hylo]) hv hN2 hN1]
    unfold Cells.asinListed; rw [hl]; rfl

end Mathri.Atan.F32.CR

namespace Mathri.TMD

open Mathri.Atan.F32.CR

/-- **The statement of the axiom `asinf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem asinf_tmd_proved : ArcTMD Real.arcsin (· < 0x3f800001) asinfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    exact hard_word x hy
  · rename_i hy
    exact asin_good x hx hdom hy

end Mathri.TMD
