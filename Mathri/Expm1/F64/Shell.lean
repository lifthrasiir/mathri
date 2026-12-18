/-
The shell of the binary64 `expm1` (`Mathri.Expm1.em64G`): the special inputs and the ends
(`em64G_ends`), and on a finite input below `1024·log 2` which branch runs (`em64G_fin`):

* `|x| < 2^-54`: `x`;
* `2^-54 ≤ |x| < 1/16`: the polynomial path;
* `1/16 ≤ |x|`, `-t < x ≤ (1024 - 2^-45)·log 2`: the exp path, `t = 0x1.2b708872320e2p5`;
* `x ≤ -t`: `-1`.
-/
module

public import Mathri.Expm1.F64.Fn
public import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.Exp.F64.Spec
import Mathri.Exp2.F64.Spec

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (inf64 ninf64)

/-- `t = 0x1.2b708872320e2p5`: from `-t` down, `-1`. -/
noncomputable def emLoT : ℝ := 5267796835639522 / 2 ^ 47

theorem wordAbs_emTiny : wordAbs 0x3c90000000000000 = 1 / 2 ^ 54 := by unfold wordAbs; norm_num
theorem wordAbs_emPoly : wordAbs 0x3fb0000000000000 = 1 / 16 := by unfold wordAbs; norm_num
theorem wordAbs_emLo : wordAbs 0x4042b708872320e2 = emLoT := by unfold wordAbs emLoT; norm_num

private theorem c_tiny : wTinyE.toNat = 0x3c90000000000000 := rfl
private theorem c_poly : wPolyE.toNat = 0x3fb0000000000000 := rfl
private theorem c_hi : wHiE.toNat = 0x40862e42fefa39f0 := rfl
private theorem c_lo : wLoE.toNat = 2 ^ 63 + 0x4042b708872320e2 := rfl
private theorem c_loAbs : wLoAbsE.toNat = 0x4042b708872320e2 := rfl
private theorem c_s : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
private theorem c_inf : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
private theorem c_ninf : (0xfff0000000000001#64).toNat = 2 ^ 63 + 0x7ff0000000000001 := rfl
private theorem c_ninf0 : (0xfff0000000000000#64).toNat = 2 ^ 63 + 0x7ff0000000000000 := rfl

theorem or_flag_pos (P Q : Prop) [Decidable P] [Decidable Q] :
    (0 < ((if P then 1#64 else 0#64) ||| (if Q then 1#64 else 0#64)).toNat) ↔ (P ∨ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs below `1024·log 2`.** -/
theorem em64G_fin (poly ex : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hhi : val x < 1024 * Real.log 2) :
    (|val x| < 1 / 2 ^ 54 ∧ em64G poly ex x = x) ∨
      (1 / 2 ^ 54 ≤ |val x| ∧ |val x| < 1 / 16 ∧ em64G poly ex x = poly x) ∨
      (1 / 16 ≤ |val x| ∧ -emLoT < val x ∧ val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 ∧
        em64G poly ex x = ex x) ∨
      (val x ≤ -emLoT ∧ em64G poly ex x = mlo64) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  have hL := Mathri.Real.log2_pos
  unfold em64G
  simp only [word64_toNat, word64_abs_toNat, c_tiny, c_poly, c_hi, c_loAbs, c_s, c_inf, c_ninf0, c_ninf,
    or_flag_pos]
  set W := ExecFloat.Binary.toNatBits x
  by_cases h2 : W % 2 ^ 63 < 0x3fb0000000000000
  · simp only [h2, ite_true]
    by_cases h1 : W % 2 ^ 63 < 0x3c90000000000000
    · left
      have := (word_cmp hx (c := 0x3c90000000000000) (by norm_num)).1 h1
      rw [wordAbs_emTiny] at this
      simp only [h1, ite_true]; exact ⟨this, trivial⟩
    · right; left
      have ht := word_ge hx (c := 0x3c90000000000000) (by norm_num) h1
      rw [wordAbs_emTiny] at ht
      have h2' := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 h2
      rw [wordAbs_emPoly] at h2'
      simp only [h1, ite_false]; exact ⟨ht, h2', trivial⟩
  have hp := word_ge hx (c := 0x3fb0000000000000) (by norm_num) h2
  rw [wordAbs_emPoly] at hp
  simp only [h2, ite_false]
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  by_cases hor : W % 2 ^ 63 < 0x4042b708872320e2 ∨ W < 0x40862e42fefa39f0
  · right; right; left
    simp only [hor, ite_true]
    by_cases hposW : W < 2 ^ 63
    · have hpos := (sign_word hx h0).1 hposW
      have hWlt : W < 0x40862e42fefa39f0 := by
        rcases hor with ha | hlt
        · have : W = W % 2 ^ 63 := (Nat.mod_eq_of_lt hposW).symm; omega
        · exact hlt
      have hb := Mathri.Exp.word_le hx (c := 0x40862e42fefa39ef) (by norm_num) (by omega)
      rw [Mathri.Exp.wordAbs_hiE', abs_of_pos hpos] at hb
      refine ⟨hp, by linarith only [hpos, show (0 : ℝ) < emLoT by unfold emLoT; norm_num], ?_, trivial⟩
      linarith only [hb, Mathri.Exp.hiE_le]
    · have hneg := (sign_word hx h0).2 (by omega)
      have halt : W % 2 ^ 63 < 0x4042b708872320e2 := by
        rcases hor with ha | hlt
        · exact ha
        · omega
      have hb := (word_cmp hx (c := 0x4042b708872320e2) (by norm_num)).1 halt
      rw [wordAbs_emLo, abs_of_neg hneg] at hb
      exact ⟨hp, by linarith only [hb], by nlinarith only [hneg, hL], trivial⟩
  simp only [hor, ite_false]
  push Not at hor
  by_cases h4 : W < 2 ^ 63
  · exfalso
    have hpos := (sign_word hx h0).1 h4
    have hb := word_ge hx (c := 0x40862e42fefa39f0) (by norm_num) (by omega)
    rw [Mathri.Exp.wordAbs_hiE, abs_of_pos hpos] at hb
    linarith only [hb, Mathri.Exp.hiE_ge, hhi]
  · right; right; right
    have hneg := (sign_word hx h0).2 (by omega)
    have h6 : W < 2 ^ 63 + 0x7ff0000000000000 := by omega
    simp only [h4, h6, ite_false, ite_true]
    have hb := word_ge hx (c := 0x4042b708872320e2) (by norm_num) (by omega)
    rw [wordAbs_emLo, abs_of_neg hneg] at hb
    exact ⟨by linarith only [hb], trivial⟩

set_option maxRecDepth 100000 in
/-- **The ends and the special inputs**, for any paths. -/
theorem em64G_ends (poly ex : Binary64 → Binary64) : Expm1Ends64 (em64G poly ex) := by
  refine ⟨fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hf := sp64_fin_lt hx
    have hw := toNatBits_lt64 x
    have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hxp : 0 < val x := by linarith only [h, hL]
    have hn0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word_normal (by rw [abs_of_pos hxp]; linarith only [h, hL])
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (sign_word hx hn0).2 (by omega); linarith only [this, hxp]
    have hb : ¬ ExecFloat.Binary.toNatBits x < 0x40862e42fefa39f0 := by
      intro hc
      have hb := Mathri.Exp.word_le hx (c := 0x40862e42fefa39ef) (by norm_num) (by omega)
      rw [Mathri.Exp.wordAbs_hiE', abs_of_pos hxp] at hb
      linarith only [hb, Mathri.Exp.hiE_le, h, hL]
    unfold em64G inf64
    simp only [word64_toNat, word64_abs_toNat, c_tiny, c_poly, c_hi, c_loAbs, c_s, c_inf, c_ninf0, c_ninf,
      or_flag_pos]
    have e2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 := by omega
    have eor : ¬ (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4042b708872320e2 ∨
        ExecFloat.Binary.toNatBits x < 0x40862e42fefa39f0) := by omega
    have e3 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by omega
    simp only [e2, eor, hs, e3, ite_false, ite_true]
  · have hn := sp64_nan_word hx
    have hw := toNatBits_lt64 x
    unfold em64G
    simp only [word64_toNat, word64_abs_toNat, c_tiny, c_poly, c_hi, c_loAbs, c_s, c_inf, c_ninf0, c_ninf,
      or_flag_pos]
    have e2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 := by omega
    have eor : ¬ (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4042b708872320e2 ∨
        ExecFloat.Binary.toNatBits x < 0x40862e42fefa39f0) := by omega
    simp only [e2, eor, ite_false]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have e4 : ¬ ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by omega
      simp only [hs, e4, ite_true, ite_false]; decide
    · have e5 : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x7ff0000000000001 := by omega
      have e6 : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x7ff0000000000000 := by omega
      simp only [hs, e5, e6, ite_false]; decide
  · unfold em64G inf64; simp +decide only [ite_true, ite_false]
  · unfold em64G ninf64 mone64; simp +decide only [ite_true, ite_false]
  · have hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000 := by
      by_contra hc
      have := word_ge hx (c := 0x3c90000000000000) (by norm_num) hc
      rw [wordAbs_emTiny, h0, abs_zero] at this; norm_num at this
    have hp : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 := by omega
    unfold em64G
    simp only [word64_abs_toNat, c_tiny, c_poly, hp, hb, ite_true]

end Mathri.Expm1
