/-
The shell of `compoundnf` (`Mathri.Compoundn.cmfG`) keeps its promises around any core: the special
values of Annex F (`cmfG_ends`), and on `CompoundnDom32` the core's word (`cmfG_dom`).
-/
module

public import Mathri.Compoundn.F32.Fn
public import Mathri.Compoundn.Spec
import Mathri.Pow.F32.Shell
import Mathri.Pow.ShellN
import Mathri.Log2p1.F32.Word
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log2p1
open Mathri.F32 (ax_toNat wordOf wordOf_toNat word_not_nan word_inf word_fin word_zero
  word_nonzero fin_of_magword inf_of_magword nan_not_fin nan_of_word bits32_lt word_cmp32
  wordAbs32 val_word_sign nan_ax)

set_option exponentiation.threshold 2000

private theorem wordAbs_one : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num

/-- The words below `-1`: `0xbf800000 < B ≤ 0xff800000`. -/
private theorem below_iff (x : Binary32) :
    ((F32.Fin32 x ∧ F32.val x < -1) ∨ (PInf ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite x ∧
      PNeg ExecFloat.Binary.toNatBits pw32 x)) ↔
      0xbf800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≤ 0xff800000 := by
  have hB := bits32_lt x
  unfold PInf PNeg pw32
  simp only []
  constructor
  · rintro (⟨hf, hv⟩ | ⟨⟨hf, hn⟩, hs⟩)
    · have h1 := word_fin hf
      have h2 := neg_word hf (by linarith only [hv])
      obtain ⟨-, -, h3⟩ := word_cmp32 hf (c := 0x3f800000) (by norm_num)
      have h4 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 := by
        intro h
        rcases Nat.lt_or_eq_of_le h with h | h
        · have := (word_cmp32 hf (c := 0x3f800000) (by norm_num)).1 h
          rw [wordAbs_one, abs_of_neg (by linarith only [hv])] at this; linarith only [this, hv]
        · have := (word_cmp32 hf (c := 0x3f800000) (by norm_num)).2.1 h
          rw [wordAbs_one, abs_of_neg (by linarith only [hv])] at this; linarith only [this, hv]
      clear h3
      omega
    · have := word_inf hf hn
      omega
  · rintro ⟨h1, h2⟩
    by_cases he : ExecFloat.Binary.toNatBits x = 0xff800000
    · right
      have := inf_of_magword (x := x) (by omega)
      exact ⟨this, by omega⟩
    · left
      have hf := fin_of_magword (x := x) (by omega)
      refine ⟨hf, ?_⟩
      have hneg := (val_word_sign x hf).2.1 (by omega)
      have := (word_cmp32 hf (c := 0x3f800000) (by norm_num)).2.2 (by omega)
      rw [wordAbs_one] at this
      rcases abs_cases (F32.val x) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith only [h, this, hneg]

private theorem sub_dec (x : Binary32) :
    decide ((wordOf x - 0xbf800001#32).toNat < (0x40000000#32).toNat) =
      decide (0xbf800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x ≤ 0xff800000) := by
  have hB := bits32_lt x
  apply decide_eq_decide.2
  rw [BitVec.toNat_sub, wordOf_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem ax_dec (x : Binary32) :
    decide (wordOf x &&& 0x7fffffff#32 = 0#32) = decide (ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0) := by
  apply decide_eq_decide.2
  rw [← BitVec.toNat_inj, ax_toNat]; rfl

private theorem eq_dec (x : Binary32) (c : ℕ) (hc : c < 2 ^ 32) :
    decide (wordOf x = BitVec.ofNat 32 c) = decide (ExecFloat.Binary.toNatBits x = c) := by
  rw [bv32_eq_dec _ _ hc, wordOf_toNat]

private theorem nneg_dec (n : BitVec 64) :
    decide ((0x7fffffffffffffff#64).toNat < n.toNat) = decide (n.toInt < 0) :=
  decide_eq_decide.2 (nneg_iff n)

private theorem dom_false {x : Binary32} (h : ¬ (F32.Fin32 x ∧ -1 < F32.val x)) :
    lpDom (wordOf x) = false := by
  cases hd : lpDom (wordOf x)
  · rfl
  · exact absurd ((lpDom_iff x).1 hd) h

section
variable (mag : Binary32 → BitVec 64 → BitVec 32)

/-- `cmfG` with the word tests on numbers. -/
private theorem cmfG_eq (x : Binary32) (n : BitVec 64) : cmfG mag x n =
    let B := ExecFloat.Binary.toNatBits x
    if lpDom (wordOf x) then
      (if decide (B % 2 ^ 31 = 0) then ExecFloat.Binary.ofNatBits 0x3f800000
      else if decide (n = 0#64) then ExecFloat.Binary.ofNatBits 0x3f800000
      else ofW32 (mag x n))
    else if decide (n = 0#64) then
      (if decide (0xbf800000 < B ∧ B ≤ 0xff800000) then ExecFloat.Binary.ofNatBits 0x7fc00000
      else ExecFloat.Binary.ofNatBits 0x3f800000)
    else if decide (B = 0xbf800000) then
      (if decide (n.toInt < 0) then ExecFloat.Binary.ofNatBits 0x7f800000 else ExecFloat.Binary.ofNatBits 0)
    else if decide (B = 0x7f800000) then
      (if decide (n.toInt < 0) then ExecFloat.Binary.ofNatBits 0 else ExecFloat.Binary.ofNatBits 0x7f800000)
    else ExecFloat.Binary.ofNatBits 0x7fc00000 := by
  unfold cmfG
  simp only [ax_dec, sub_dec, nneg_dec, eq_dec x 0xbf800000 (by norm_num), eq_dec x 0x7f800000 (by norm_num),
    ofW32_ofNat _ (by norm_num : 0x7fc00000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0x7f800000 < 2 ^ 32),
    ofW32_ofNat _ (by norm_num : 0x3f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0 < 2 ^ 32)]

private theorem nan_word : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true := by
  decide

/-- **The special values of `compoundnf`**, around any core. -/
theorem cmfG_ends : CompoundnEnds32 (cmfG mag) := by
  unfold CompoundnEnds32 CompoundnEnds
  simp only [cmfG_eq]
  refine ⟨fun x hb => ?_, fun x n hb => ?_, fun x n hx hn => ?_, fun x n hz => ?_,
    fun x n hf hv hn => ?_, fun x n hi hs hn => ?_⟩
  · rw [below_iff] at hb
    cases hd : lpDom (wordOf x)
    · simp only [hb, decide_false, ite_false, Bool.false_eq_true]; rfl
    · by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 <;>
        simp only [h0, decide_false, decide_true, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  · have hd : lpDom (wordOf x) = false := by
      apply dom_false
      rintro ⟨hf, hl⟩
      rcases hb with ⟨-, h⟩ | ⟨⟨h, -⟩, -⟩
      · linarith only [h, hl]
      · rw [hf] at h; exact Bool.noConfusion h
    rw [below_iff] at hb
    have e1 : ExecFloat.Binary.toNatBits x ≠ 0xbf800000 := by omega
    have e2 : ExecFloat.Binary.toNatBits x ≠ 0x7f800000 := by omega
    by_cases hn : n = 0#64
    · simp only [hd, hn, hb, decide_true, ite_true, ite_false, Bool.false_eq_true]; exact nan_word
    · simp only [hd, hn, e1, e2, decide_false, ite_false, Bool.false_eq_true]; exact nan_word
  · have hd : lpDom (wordOf x) = false := dom_false (fun h => nan_not_fin hx h.1)
    have hw := nan_ax hx
    rw [ax_toNat] at hw
    simp only [BitVec.toNat_ofNat] at hw
    have e1 : ExecFloat.Binary.toNatBits x ≠ 0xbf800000 := by omega
    have e2 : ExecFloat.Binary.toNatBits x ≠ 0x7f800000 := by omega
    simp only [hd, n_ne_dec n hn, e1, e2, decide_false, ite_false, Bool.false_eq_true]; exact nan_word
  · obtain ⟨hf, h0⟩ := hz
    have hd : lpDom (wordOf x) = true := (lpDom_iff x).2 ⟨hf, by rw [h0]; norm_num⟩
    simp only [hd, word_zero hf h0, decide_true, ite_true]; rfl
  · have hd : lpDom (wordOf x) = false := dom_false (fun h => by linarith only [h.2, hv])
    have hw : ExecFloat.Binary.toNatBits x = 0xbf800000 := by
      have h1 := neg_word hf (by rw [hv]; norm_num)
      have h2 := (word_cmp32 hf (c := 0x3f800000) (by norm_num)).2.1
      have h3 := word_cmp32 hf (c := 0x3f800000) (by norm_num)
      rw [wordAbs_one, hv] at h3
      have : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by
        rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h | h | h
        · have := h3.1 h; norm_num at this
        · exact h
        · have := h3.2.2 h; norm_num at this
      have := bits32_lt x
      clear h2 h3
      omega
    simp only [hd, n_ne_dec n hn, hw, decide_true, ite_false, ite_true, Bool.false_eq_true]
    by_cases h : n.toInt < 0 <;>
      simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
    rfl
  · obtain ⟨hf, hnan⟩ := hi
    have hd : lpDom (wordOf x) = false := dom_false (fun h => Bool.false_ne_true (hf.symm.trans h.1))
    have hw : ExecFloat.Binary.toNatBits x = 0x7f800000 := by
      have := word_inf hf hnan
      unfold PNeg pw32 at hs; simp only [] at hs
      have := bits32_lt x
      omega
    simp only [hd, n_ne_dec n hn, hw, decide_true, ite_false, ite_true, Bool.false_eq_true]
    by_cases h : n.toInt < 0 <;>
      simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl

/-- **The shell on `CompoundnDom32`**: the core's word. -/
theorem cmfG_dom {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n) :
    cmfG mag x n = ofW32 (mag x n) := by
  obtain ⟨hf, hl, h0, hn⟩ := hd
  rw [cmfG_eq]
  have hdm : lpDom (wordOf x) = true := (lpDom_iff x).2 ⟨hf, hl⟩
  simp only [hdm, word_nonzero hf h0, n_ne_dec n hn, decide_false, ite_true, ite_false, Bool.false_eq_true]
end

end Mathri.Compoundn
