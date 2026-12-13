/-
Words of the binary64 `atan2` (`Mathri.Atan2.atan2G`, `Mathri.Atan2.a2Gen`):

* NaNs, infinities, zeros and finite values read off the word without its sign bit;
* `w64_abs`: that word is `|x|`, for every finite `x` (subnormal ones included);
* `w64_cs`: a magnitude with the sign bit of `y` (the copysign of the shell);
* `w64_lt`, `w64_le_of_val`: the order of nonnegative finite words is that of their values;
* `w64_norm`: the word arithmetic of `a2Norm`, which trades a normal word's exponent for that of
  another (`Mathri.F64.scale_word`).
-/
module

public import Mathri.Atan2.F64.Fn
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## NaNs, infinities and zeros -/

/-- Above the word of `∞` (without the sign bit), a NaN. -/
private theorem w64_nan_of_word {x : Binary64} (h : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ExecFloat.Binary.isNaN x = true := by
  obtain ⟨m, hm⟩ : ∃ m : Model F64.fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hn : ExecFloat.Binary.isNaN x = m.isNaN := by rw [← hm]; rfl
  obtain ⟨-, hE, hF⟩ := F64.fields_of_word m
  have hlt := toNatBits_lt64 x
  have he : m.expField = 2047 := by rw [hE, ← hb]; omega
  have hf : m.fracField ≠ 0 := by rw [hF, ← hb]; omega
  have henc : F64.fmt.encoding = .ieee := by decide
  have h2047 : F64.fmt.expAllOnesNat = 2047 := by decide
  rw [hn]
  simp [Model.isNaN, henc, Model.IEEE.isNaN, h2047, he, hf]

theorem w64_not_nan {x : Binary64} (h : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x7ff0000000000000 := by
  by_contra hc; push Not at hc
  rw [w64_nan_of_word hc] at h; exact Bool.noConfusion h

theorem w64_inf {x : Binary64} (hf : ExecFloat.Binary.isFinite x = false)
    (hn : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by
  have h1 := w64_not_nan hn
  have h2 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; rw [(fin_iff_word64 x).2 h] at hf; exact Bool.noConfusion hf
  have := toNatBits_lt64 x
  omega

theorem w64_fin {x : Binary64} (hf : Fin64 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
  have := Mathri.F64.sp64_fin_lt hf; omega

theorem w64_zero {x : Binary64} (hf : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := Mathri.F64.sp64_zero hf h0

theorem w64_nonzero {x : Binary64} (hf : Fin64 x) (h0 : val x ≠ 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0 ((val_word_sign x hf).2.2.2 h)

theorem w64_not_nan_of_fin {x : Binary64} (h : Fin64 x) : ExecFloat.Binary.isNaN x = false := by
  cases hn : ExecFloat.Binary.isNaN x
  · rfl
  · exact absurd h (Mathri.F64.sp64_nan_not_fin hn)

/-! ## Bits -/

theorem getElem_sign64 (i : Nat) (hi : i < 64) :
    (0x8000000000000000#64)[i] = decide (i = 63) := by
  rw [BitVec.getElem_eq_testBit_toNat]; show Nat.testBit (2 ^ 63) i = _
  rw [Nat.testBit_two_pow]; exact decide_eq_decide.mpr eq_comm

private theorem getElem_mag64 (i : Nat) (hi : i < 64) :
    (0x7fffffffffffffff#64)[i] = decide (i < 63) := by
  rw [BitVec.getElem_eq_testBit_toNat]; show Nat.testBit (2 ^ 63 - 1) i = _
  rw [Nat.testBit_two_pow_sub_one]

/-- Setting the sign bit of a magnitude flips it. -/
private theorem magAnd_or_sign64 (w : BitVec 64) : (w &&& 0x7fffffffffffffff#64) ||| 0x8000000000000000#64 =
    (w &&& 0x7fffffffffffffff#64) ^^^ 0x8000000000000000#64 := by
  ext i hi
  rw [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and, getElem_sign64 i hi,
    getElem_mag64 i hi]
  by_cases h : i = 63
  · subst h; simp
  · simp [h]

/-- Clearing the sign bit of a word with the sign bit set flips it. -/
private theorem magAnd_of_neg (w : BitVec 64) (h : 2 ^ 63 ≤ w.toNat) :
    w &&& 0x7fffffffffffffff#64 = w ^^^ 0x8000000000000000#64 := by
  have m63 : w[63] = true := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have := w.isLt
    simp only [decide_eq_true_eq]; omega
  ext i hi
  rw [BitVec.getElem_xor, BitVec.getElem_and, getElem_sign64 i hi, getElem_mag64 i hi]
  by_cases h : i = 63
  · subst h; simp [m63]
  · simp only [h, decide_false, Bool.xor_false]
    simp only [show i < 63 by omega, decide_true, Bool.and_true]

/-! ## `|x|` and the sign of `y` -/

/-- The word of `|x|` (the word without its sign bit): finite, of value `|x|`. -/
theorem w64_abs {x : Binary64} (hx : Fin64 x) :
    Fin64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) ∧
      ExecFloat.Binary.toNatBits (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) = |val x| := by
  have hw := toNatBits_lt64 x
  have ht : ExecFloat.Binary.toNatBits (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := toNatBits_ofNatBits_lt _ (by omega)
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
      Nat.mod_eq_of_lt hs
    have hd : d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = x := by
      rw [e]; exact ExecFloat.Binary.ofNatBits_toNatBits x
    refine ⟨by rw [hd]; exact hx, ht, ?_⟩
    rw [hd, abs_of_nonneg (s0 hs)]
  · have hd : d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = -x := by
      rw [← sp64_xor_neg, ← magAnd_of_neg _ (by rw [sp64_bits]; omega)]
      show d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = d64 (absW x).toNat
      rw [sp64_absW]
    refine ⟨by rw [hd]; exact neg_fin hx, ht, ?_⟩
    rw [hd, val_neg hx, abs_of_nonpos (s1 (by omega))]

/-- **The sign of `y` on the magnitude of `r`** (the shell's copysign). -/
theorem w64_cs (r y : Binary64) :
    (ExecFloat.Binary.ofNatBits (((bits64 r &&& 0x7fffffffffffffff#64) |||
        (bits64 y &&& 0x8000000000000000#64)).toNat) : Binary64) =
      if ExecFloat.Binary.toNatBits y < 2 ^ 63 then d64 (ExecFloat.Binary.toNatBits r % 2 ^ 63)
      else -(d64 (ExecFloat.Binary.toNatBits r % 2 ^ 63)) := by
  have hm : (bits64 r &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits r % 2 ^ 63 :=
    sp64_absW r
  have hw := toNatBits_lt64 r
  rw [show bits64 y = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) from rfl,
    sp64_sign_mask _ (toNatBits_lt64 y)]
  split_ifs
  · rw [BitVec.or_zero, hm]
  · have e : bits64 r &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits (d64 (ExecFloat.Binary.toNatBits r % 2 ^ 63))) := by
      apply BitVec.eq_of_toNat_eq
      rw [hm, BitVec.toNat_ofNat, toNatBits_ofNatBits_lt _ (by omega)]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [magAnd_or_sign64, e, sp64_xor_neg]

/-! ## Order -/

set_option maxRecDepth 8000 in
/-- A nonnegative finite word: finite. -/
private theorem w64_fin_of {w : ℕ} (h : w < 0x7ff0000000000000) : Fin64 (d64 w) := by
  show ExecFloat.Binary.isFinite _ = true
  rw [fin_iff_word64, toNatBits_ofNatBits_lt _ (by omega)]; omega

set_option maxRecDepth 8000 in
/-- A nonnegative normal word: its value is `wordAbs`. -/
theorem w64_val_normal {w : ℕ} (h1 : 2 ^ 52 ≤ w) (h2 : w < 0x7ff0000000000000) :
    val (d64 w) = wordAbs w := by
  have ht := toNatBits_ofNatBits_lt (w := w) (by omega)
  rw [val_word (w64_fin_of h2) (by rw [ht]; omega), ht]
  simp only [show w < 2 ^ 63 by omega, ite_true, one_mul, Nat.mod_eq_of_lt (show w < 2 ^ 63 by omega)]

set_option maxRecDepth 8000 in
private theorem w64_nonneg {w : ℕ} (h : w < 0x7ff0000000000000) : 0 ≤ val (d64 w) := by
  have ht := toNatBits_ofNatBits_lt (w := w) (by omega)
  exact (val_word_sign _ (w64_fin_of h)).1 (by rw [ht]; omega)

set_option maxRecDepth 8000 in
/-- **The order of nonnegative words is that of their values.** -/
theorem w64_lt {w1 w2 : ℕ} (h : w1 < w2) (h2 : w2 < 0x7ff0000000000000) :
    val (d64 w1) < val (d64 w2) := by
  by_cases n2 : w2 < 2 ^ 52
  · rw [(val_sub_word (by omega : w1 < 2 ^ 52)).2, (val_sub_word n2).2]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_zpow_pos _)
  · rw [w64_val_normal (by omega) h2]
    by_cases n1 : w1 < 2 ^ 52
    · have a := abs_val_lt_of_word (x := d64 w1)
        (by rw [toNatBits_ofNatBits_lt _ (by omega)]; omega)
      have b := (wordAbs_bounds w2).1
      have c : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (((w2 / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact ((le_abs_self _).trans_lt a).trans_le (c.trans b)
    · rw [w64_val_normal (by omega) (by omega)]
      exact wordAbs_lt (by omega) h

/-- A positive finite value: its word is below `2^63` and that of `∞`. -/
theorem w64_pos_word {a : Binary64} (fa : Fin64 a) (ha : 0 < val a) :
    ExecFloat.Binary.toNatBits a < 0x7ff0000000000000 := by
  have hs : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign a fa).2.1 (by omega)
    linarith
  have := w64_fin fa
  rwa [Nat.mod_eq_of_lt hs] at this

/-- The words of two positive finite values are in the order of the values. -/
theorem w64_le_of_val {a b : Binary64} (fa : Fin64 a) (ha : 0 < val a)
    (hab : val a ≤ val b) : ExecFloat.Binary.toNatBits a ≤ ExecFloat.Binary.toNatBits b := by
  by_contra h
  push Not at h
  have := w64_lt h (w64_pos_word fa ha)
  rw [show d64 (ExecFloat.Binary.toNatBits a) = a from ExecFloat.Binary.ofNatBits_toNatBits a,
    show d64 (ExecFloat.Binary.toNatBits b) = b from ExecFloat.Binary.ofNatBits_toNatBits b] at this
  linarith

/-! ## The exponent trade of `a2Norm` -/

set_option maxRecDepth 8000 in
/-- `w - ((bw >>> 52) <<< 52) + (1022·2^52)` adds `(1022 - E)·2^52` to `w`, `E = bw / 2^52`. -/
private theorem w64_norm_eq (w bw : ℕ) (hbw : bw < 2 ^ 63) :
    BitVec.ofNat 64 w - ((BitVec.ofNat 64 bw >>> 52) <<< 52) + BitVec.ofNat 64 wHalfE =
      BitVec.ofNat 64 w + BitVec.ofInt 64 ((1022 - ((bw / 2 ^ 52 : ℕ) : ℤ)) * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  have e1 : ((BitVec.ofNat 64 bw >>> 52) <<< 52).toNat = bw / 2 ^ 52 * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bw < 2 ^ 64), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub, e1, BitVec.toNat_add, BitVec.toNat_ofInt]
  simp only [BitVec.toNat_ofNat, wHalfE]
  omega

set_option maxRecDepth 8000 in
/-- **`a2Norm`**: on a normal positive `v` and the word `bw` of a normal `b` (exponent field `E`),
the value `v·2^(1022 - E)`, when it is normal and finite. -/
theorem w64_norm {v : Binary64} (fv : Fin64 v) (bw : ℕ) (hbw : bw < 2 ^ 63)
    (h1 : 2 ^ (-1022 : ℤ) ≤ val v)
    (h2 : 2 ^ (-1022 : ℤ) ≤ val v * 2 ^ (1022 - ((bw / 2 ^ 52 : ℕ) : ℤ)))
    (h3 : val v * 2 ^ (1022 - ((bw / 2 ^ 52 : ℕ) : ℤ)) < 2 ^ (1024 : ℤ)) :
    Fin64 (a2Norm (bits64 v) (BitVec.ofNat 64 bw)) ∧
      val (a2Norm (bits64 v) (BitVec.ofNat 64 bw)) =
        val v * 2 ^ (1022 - ((bw / 2 ^ 52 : ℕ) : ℤ)) := by
  unfold a2Norm
  rw [show bits64 v = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) from rfl, w64_norm_eq _ _ hbw]
  exact scale_word fv _ h1 h2 h3

end Mathri.Atan2
