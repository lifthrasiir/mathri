/-
The shell of the binary64 `compoundn` (`Mathri.Compoundn.compoundnG`) keeps its promises around any
core: the special values of Annex F (`compoundnG_ends`), and on `CompoundnDom64` the core's word
(`compoundnG_dom`). As `compoundnf`'s (`Mathri.Compoundn.cmfG_ends`), on 64-bit words.
-/
module

public import Mathri.Compoundn.F64.Fn
public import Mathri.Compoundn.Spec
import Mathri.Pow.ShellN
import Mathri.Pow.F64.Shell
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

set_option exponentiation.threshold 2000

private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

private theorem bits_lt (x : Binary64) : ExecFloat.Binary.toNatBits x < 2 ^ 64 := toNatBits_lt64 x

/-- A negative finite `x` has its sign bit set. -/
private theorem neg_word64 {x : Binary64} (hf : Fin64 x) (h : val x < 0) :
    2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
  by_contra hc
  have := (val_word_sign x hf).1 (by omega)
  linarith only [this, h]

/-- `|x| < 1` from the word, for a finite `x`. -/
private theorem lt1_iff {x : Binary64} (hf : Fin64 x) :
    |val x| < 1 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
  have h := word_cmp hf (c := 0x3ff0000000000000) (by norm_num)
  rw [wa_one] at h
  constructor
  · intro hv
    by_contra hc
    rcases Nat.lt_or_ge 0x3ff0000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with k | k
    · linarith only [h.2.2 k, hv]
    · linarith only [h.2.1 (by omega), hv]
  · exact h.1

/-- The words of a finite `x > -1`: below `+∞`, or negative above `-1`. -/
theorem cn_dom_iff (x : Binary64) :
    (Fin64 x ∧ -1 < val x) ↔ (ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbff0000000000000)) := by
  have hB := bits_lt x
  constructor
  · rintro ⟨hf, hv⟩
    have hw := word_fin hf
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
    · left; omega
    · right
      have h0 := (val_word_sign x hf).2.1 k
      have : |val x| < 1 := by rw [abs_of_nonpos h0]; linarith only [hv]
      have := (lt1_iff hf).1 this
      omega
  · rintro (h | ⟨h1, h2⟩)
    · have hf : Fin64 x := fin_of_magword (by omega)
      have := (val_word_sign x hf).1 (by omega)
      exact ⟨hf, by linarith only [this]⟩
    · have hf : Fin64 x := fin_of_magword (by omega)
      have := (lt1_iff hf).2 (by omega)
      exact ⟨hf, by linarith only [(abs_lt.1 this).1]⟩

/-- The words below `-1`: `0xbff0… < B ≤ 0xfff0…`. -/
private theorem below_iff (x : Binary64) :
    ((Fin64 x ∧ val x < -1) ∨ (PInf ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite x ∧
      PNeg ExecFloat.Binary.toNatBits pw64 x)) ↔
      0xbff0000000000000 < ExecFloat.Binary.toNatBits x ∧
        ExecFloat.Binary.toNatBits x ≤ 0xfff0000000000000 := by
  have hB := bits_lt x
  unfold PInf PNeg pw64
  simp only []
  constructor
  · rintro (⟨hf, hv⟩ | ⟨⟨hf, hn⟩, hs⟩)
    · have h1 := word_fin hf
      have h2 := neg_word64 hf (by linarith only [hv])
      have h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3ff0000000000000 := by
        intro h
        have k := word_cmp hf (c := 0x3ff0000000000000) (by norm_num)
        rw [wa_one, abs_of_neg (by linarith only [hv])] at k
        rcases Nat.lt_or_eq_of_le h with h | h
        · linarith only [k.1 h, hv]
        · linarith only [k.2.1 h, hv]
      omega
    · have := word_inf hf hn
      omega
  · rintro ⟨h1, h2⟩
    by_cases he : ExecFloat.Binary.toNatBits x = 0xfff0000000000000
    · right
      have := inf_of_magword (x := x) (by omega)
      exact ⟨this, by omega⟩
    · left
      have hf : Fin64 x := fin_of_magword (by omega)
      refine ⟨hf, ?_⟩
      have hneg := (val_word_sign x hf).2.1 (by omega)
      have := (word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).2.2 (by omega)
      rw [wa_one] at this
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith only [h, this, hneg]

private theorem dom_dec (x : Binary64) :
    decide ((word64 x).toNat <
      (0x7ff0000000000000#64 + ((word64 x >>> 63) <<< 62)).toNat) =
    decide (ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbff0000000000000)) := by
  have hB := bits_lt x
  apply decide_eq_decide.2
  have e : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, e]
  simp only [BitVec.toNat_ofNat]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
  · have : ExecFloat.Binary.toNatBits x >>> 63 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt k
    rw [this]; norm_num; omega
  · have : ExecFloat.Binary.toNatBits x >>> 63 = 1 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [this]; norm_num; omega

private theorem sub_dec (x : Binary64) :
    decide ((word64 x - 0xbff0000000000001#64).toNat < (0x4000000000000000#64).toNat) =
      decide (0xbff0000000000000 < ExecFloat.Binary.toNatBits x ∧
        ExecFloat.Binary.toNatBits x ≤ 0xfff0000000000000) := by
  have hB := bits_lt x
  apply decide_eq_decide.2
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB]
  omega

private theorem ax_dec (x : Binary64) :
    decide (word64 x &&& 0x7fffffffffffffff#64 = 0#64) =
      decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) := by
  apply decide_eq_decide.2
  rw [← BitVec.toNat_inj]
  have := sp64_absW x
  exact ⟨fun h => by rw [← this]; exact h, fun h => by rw [this]; exact h⟩

private theorem eq_dec (x : Binary64) (c : ℕ) (hc : c < 2 ^ 64) :
    decide (word64 x = BitVec.ofNat 64 c) = decide (ExecFloat.Binary.toNatBits x = c) := by
  rw [bv64_eq_dec _ _ hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits_lt x)]

private theorem nneg_dec (n : BitVec 64) :
    decide ((0x7fffffffffffffff#64).toNat < n.toNat) = decide (n.toInt < 0) :=
  decide_eq_decide.2 (nneg_iff n)

private theorem ofW64_c (c : ℕ) (hc : c < 2 ^ 64) :
    ofW64 (BitVec.ofNat 64 c) = ExecFloat.Binary.ofNatBits c := by
  unfold ofW64; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

section
variable (mag : Binary64 → BitVec 64 → BitVec 64)

/-- `compoundnG` with the word tests on numbers. -/
private theorem compoundnG_eq (x : Binary64) (n : BitVec 64) : compoundnG mag x n =
    let B := ExecFloat.Binary.toNatBits x
    if decide (B < 0x7ff0000000000000 ∨ (2 ^ 63 ≤ B ∧ B < 0xbff0000000000000)) then
      (if decide (B % 2 ^ 63 = 0) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else if decide (n = 0#64) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else ofW64 (mag x n))
    else if decide (n = 0#64) then
      (if decide (0xbff0000000000000 < B ∧ B ≤ 0xfff0000000000000) then
        ExecFloat.Binary.ofNatBits 0x7ff8000000000000
      else ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    else if decide (B = 0xbff0000000000000) then
      (if decide (n.toInt < 0) then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
        else ExecFloat.Binary.ofNatBits 0)
    else if decide (B = 0x7ff0000000000000) then
      (if decide (n.toInt < 0) then ExecFloat.Binary.ofNatBits 0
        else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
    else ExecFloat.Binary.ofNatBits 0x7ff8000000000000 := by
  unfold compoundnG
  simp only [dom_dec, ax_dec, sub_dec, nneg_dec, eq_dec x 0xbff0000000000000 (by norm_num),
    eq_dec x 0x7ff0000000000000 (by norm_num),
    ofW64_c _ (by norm_num : 0x7ff8000000000000 < 2 ^ 64),
    ofW64_c _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64),
    ofW64_c _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64), ofW64_c _ (by norm_num : 0 < 2 ^ 64)]

private theorem nan_word : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7ff8000000000000 : Binary64) = true := by
  decide

/-- **The special values of `compoundn`**, around any core. -/
theorem compoundnG_ends : CompoundnEnds64 (compoundnG mag) := by
  have hB := fun x => bits_lt x
  unfold CompoundnEnds64 CompoundnEnds
  simp only [compoundnG_eq]
  refine ⟨fun x hb => ?_, fun x n hb => ?_, fun x n hx hn => ?_, fun x n hz => ?_,
    fun x n hf hv hn => ?_, fun x n hi hs hn => ?_⟩
  · rw [below_iff] at hb
    by_cases hd : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 ∨
        (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbff0000000000000)
    · by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 <;>
        simp only [hd, h0, decide_false, decide_true, ite_true, ite_false, Bool.false_eq_true] <;> rfl
    · simp only [hd, hb, decide_false, ite_false, Bool.false_eq_true]; rfl
  · have hd : ¬ (ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 ∨
        (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbff0000000000000)) := by
      rw [← cn_dom_iff]
      rintro ⟨hf, hl⟩
      rcases hb with ⟨-, h⟩ | ⟨⟨h, -⟩, -⟩
      · linarith only [h, hl]
      · rw [hf] at h; exact Bool.noConfusion h
    rw [below_iff] at hb
    have e1 : ExecFloat.Binary.toNatBits x ≠ 0xbff0000000000000 := by omega
    have e2 : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000 := by omega
    by_cases hn : n = 0#64
    · simp only [hd, hn, hb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
      exact nan_word
    · simp only [hd, hn, e1, e2, decide_false, ite_false, Bool.false_eq_true]; exact nan_word
  · have hd : ¬ (ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 ∨
        (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbff0000000000000)) := by
      rw [← cn_dom_iff]; exact fun h => nan_not_fin hx h.1
    have hw : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      by_contra hc
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with k | k
      · have := not_nan_of_fin (fin_of_magword k); rw [hx] at this; exact Bool.noConfusion this
      · have := (inf_of_magword k).2; rw [hx] at this; exact Bool.noConfusion this
    have e1 : ExecFloat.Binary.toNatBits x ≠ 0xbff0000000000000 := by omega
    have e2 : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000 := by omega
    simp only [hd, n_ne_dec n hn, e1, e2, decide_false, ite_false, Bool.false_eq_true]; exact nan_word
  · obtain ⟨hf, h0⟩ := hz
    have hd := (cn_dom_iff x).1 ⟨hf, by rw [h0]; norm_num⟩
    simp only [hd, word_zero hf h0, decide_true, ite_true]; rfl
  · have hw : ExecFloat.Binary.toNatBits x = 0xbff0000000000000 := by
      have h1 := neg_word64 hf (by rw [hv]; norm_num)
      have h3 := word_cmp hf (c := 0x3ff0000000000000) (by norm_num)
      rw [wa_one, hv] at h3
      have : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by
        rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000000 with h | h | h
        · have := h3.1 h; norm_num at this
        · exact h
        · have := h3.2.2 h; norm_num at this
      have := bits_lt x
      clear h3
      omega
    simp only [n_ne_dec n hn, hw, decide_true, ite_false, ite_true, Bool.false_eq_true]
    by_cases h : n.toInt < 0 <;>
      simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  · obtain ⟨hf, hnan⟩ := hi
    have hw : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 := by
      have := word_inf hf hnan
      unfold PNeg pw64 at hs; simp only [] at hs
      have := bits_lt x
      omega
    simp only [n_ne_dec n hn, hw, decide_true, ite_false, ite_true, Bool.false_eq_true]
    by_cases h : n.toInt < 0 <;>
      simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl

/-- **The shell on `CompoundnDom64`**: the core's word. -/
theorem compoundnG_dom {x : Binary64} {n : BitVec 64} (hd : CompoundnDom64 x n) :
    compoundnG mag x n = ofW64 (mag x n) := by
  obtain ⟨hf, hl, h0, hn⟩ := hd
  rw [compoundnG_eq]
  have hdm := (cn_dom_iff x).1 ⟨hf, hl⟩
  simp only [hdm, word_nonzero hf h0, n_ne_dec n hn, decide_false, decide_true, ite_true, ite_false,
    Bool.false_eq_true]
end

end Mathri.Compoundn
