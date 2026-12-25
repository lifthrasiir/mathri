/-
`mathri_secf_cr` and `mathri_secf_in` keep their promises (`crFn_sec`, `inFn_sec`): the proof shared
with `cotf` and `cscf` (`Mathri.Special.Cot.F32.CR.Spec`) at `x ≠ 0`, and `sec(±0) = 1`. `|sec x| ≤ 2^61` at
every binary32, so the rounding is finite.
-/
module

public import Mathri.Special.Cot.F32.CR.Spec
public import Mathri.Special.Sec.Spec
import Mathri.Tan.F32.Lower
import Mathri.F32.Decode
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Special.Sec

open Mathri.Special.Cot Mathri.Sin Mathri.Tan Mathri.CellPoly FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

private theorem sec_le {x : Binary32} (hx : F32.Fin32 x) : |secR (F32.val x)| ≤ 2 ^ 61 := by
  have hC : 1 / 2 ^ 61 ≤ |Real.cos (F32.val x)| := by
    by_cases h : 1 / 2 ^ 26 ≤ |F32.val x|
    · exact (f32_sincos_lower61 hx h).2.1
    · have h1 := Real.one_sub_sq_div_two_le_cos (x := F32.val x)
      have h2 : |F32.val x| ≤ 1 := (not_le.1 h).le.trans (by norm_num)
      have h3 : F32.val x ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
      refine le_trans ?_ (le_abs_self _)
      linarith only [h1, h3, show (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 by norm_num]
  unfold secR
  rw [abs_div, abs_one, div_le_iff₀ (lt_of_lt_of_le (by positivity) hC)]
  linarith only [mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ 2 ^ 61),
    show (2 : ℝ) ^ 61 * (1 / 2 ^ 61) = 1 by norm_num]

private theorem one32 : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem sec_zero : secR 0 = 1 := by unfold secR; rw [Real.cos_zero, div_one]

private theorem ax_zero {x : Binary32} (h : F32.val x = 0) (hx : F32.Fin32 x) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [F32.word_abs_toNat _ (F32.bits32_lt x)]
  by_contra h'
  exact (F32.val_word_sign x hx).2.2.1 h' h

/-- `±0`: the model's result is `1`. -/
private theorem crF_zero (W : CRWords) (X : List (ℕ × ℕ)) {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x = 0) : crF .sec W X x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
  unfold crF
  dsimp only
  rw [ax_zero h hx, ite_eq_left (by decide), ite_eq_left rfl]
  rfl

private theorem inF_zero (W : CRWords) (X : List (ℕ × ℕ)) {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x = 0) : inF .sec W X x =
      (ExecFloat.Binary.ofNatBits 0x3f800000, ExecFloat.Binary.ofNatBits 0x3f800000, ()) := by
  unfold inF
  dsimp only
  rw [ax_zero h hx, ite_eq_left (by decide), ite_eq_left rfl]
  rfl

/-- `mathri_secf_cr` is correctly rounded. -/
theorem crFn_sec {P : CRTab} {W : CRWords} (hI : CRInst P W) {near : List (ℕ × ℤ)}
    (hA : Kind.sec.Cells near) {X : List (ℕ × ℕ)} (hX : excOK X near = true) {H : Mathri.IR.ExHash}
    (hok : cpHashOK H X = true) (name : String) : SecSpec32CR (crFn .sec W X H name).run := by
  rw [crFn_run .sec W hok]
  refine ⟨fun x hx => ?_, fun x hx => crF_nan .sec W X hx⟩
  by_cases h0 : F32.val x = 0
  · obtain ⟨f, v⟩ := one32
    rw [crF_zero W X hx h0, h0, sec_zero]
    refine ⟨f, ?_⟩
    have := F32.roundAt_of_onGrid (F32.onGrid_val f)
    rw [v] at this
    rw [v, this]
  · have h : F32.IsRound .nearest (secR (F32.val x)) (crF .sec W X x) := crF_isRound .sec hI hA hX hx h0
    have hm : |Model.roundAt F32.fmt (secR (F32.val x))| ≤ F32.maxR := by
      have h2 := Model.roundAt_mono F32.fmt (abs_le.1 (sec_le hx)).2 .nearest
      have h1 := Model.roundAt_mono F32.fmt (abs_le.1 (sec_le hx)).1 .nearest
      have g : F32.OnGrid ((2 : ℝ) ^ 61) := ⟨1, 61, by norm_num, by norm_num, by norm_num⟩
      have g' : F32.OnGrid (-(2 : ℝ) ^ 61) := ⟨-1, 61, by norm_num, by norm_num, by norm_num⟩
      rw [F32.roundAt_of_onGrid g] at h2
      rw [F32.roundAt_of_onGrid g'] at h1
      refine (abs_le.2 ⟨h1, h2⟩).trans ?_
      rw [F32.maxR, F32.posMax_eq]; norm_num
    unfold F32.IsRound at h
    rw [ite_eq_left hm] at h
    exact ⟨h.1, h.2.1⟩

/-- `mathri_secf_in` encloses strictly. -/
theorem inFn_sec {P : CRTab} {W : CRWords} (hI : CRInst P W) {near : List (ℕ × ℤ)}
    (hA : Kind.sec.Cells near) {X : List (ℕ × ℕ)} (hX : excOK X near = true) {H : Mathri.IR.ExHash}
    (hok : cpHashOK H X = true) (name : String) : SecSpec32In (inFn .sec W X H name).run := by
  rw [inFn_run .sec W hok]
  refine ⟨fun x hx => ?_, fun x hx => inF_nan .sec W X hx⟩
  by_cases h0 : F32.val x = 0
  · obtain ⟨f, v⟩ := one32
    dsimp only
    rw [inF_zero W X hx h0, h0, sec_zero, ← v]
    exact F32.enclX_self f
  · exact inF_enclX .sec hI hA hX hx h0

end Mathri.Special.Sec
