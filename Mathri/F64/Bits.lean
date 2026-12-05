/-
Decoding a binary64 word, as `Mathri.F32.Bits` does for binary32: the real value of a finite word
from its fields, and the low bits of a word that holds an integer of the binade `[2^52, 2^53)`.
-/
import Mathri.F64.Ops

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

set_option linter.deprecated false
set_option linter.constructorNameAsVariable false


/-- A finite word with a nonzero exponent field is a normal number. -/
theorem model_toReal_normal (x : Model fmt) (hfin : x.isFinite = true) (he : x.expField ≠ 0) :
    x.toReal = (if x.signBit then -1 else 1) * ((2 ^ 52 + x.fracField : ℕ) : ℝ) *
      (2 : ℝ) ^ ((x.expField : ℤ) - 1075) := by
  have henc : fmt.encoding = .ieee := by decide
  have hfin' : x.expField ≠ 2047 := by
    have : (2 : ℕ) ^ fmt.expWidth - 1 = 2047 := by decide
    simpa [Model.isFinite, henc, Model.IEEE.isFinite, FloatFormat.expAllOnesNat, this] using hfin
  have h2047 : fmt.expAllOnesNat = 2047 := by decide
  have hoff : fmt.ieeeNormalMantissaExpOffset = 1075 := by decide
  have hp2 : Model.pow2 fmt.fracWidth = 2 ^ 52 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp [Model.IEEE.isNaN, Model.IEEE.isInfinite, h2047, hfin']
  simp only [hc, he, hoff, hp2, Bool.false_eq_true, ite_false, beq_iff_eq]
  rw [Model.Dyadic.toReal_mk]
  simp [bpow, binaryRadix, Radix.toReal]

/-- The fraction field has 23 bits. -/
theorem fracField_lt (x : Model fmt) : x.fracField < 2 ^ 52 := by
  unfold Model.fracField FloatFormat.fracMask FloatFormat.ofWordNat
  rw [BitVec.toNat_and]
  have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.fracMaskNat fmt)).toNat = 2 ^ 52 - 1 := by
    decide
  rw [hm]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

/-- A word with a zero exponent field (zero or subnormal) is below `2^-126` in magnitude. -/
theorem model_abs_toReal_lt_of_expField_eq_zero (x : Model fmt) (he : x.expField = 0) :
    |x.toReal| < 2 ^ (-1022 : ℤ) := by
  have h2047 : fmt.expAllOnesNat = 2047 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -1074 := by decide
  have hf : x.fracField < 2 ^ 52 := fracField_lt x
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h2047, he]; simp
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
  have hsig : |(if x.signBit = true then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  cases hz : (x.fracField == 0)
  · simp only [Bool.false_eq_true, ite_false]
    rw [Model.Dyadic.toReal_mk]
    simp only [bpow, binaryRadix, Radix.toReal]
    rw [abs_mul, abs_mul, hsig, one_mul, Nat.abs_cast,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)) _)]
    generalize x.fracField = f at hf ⊢
    have hf' : (f : ℝ) < 4503599627370496 := by exact_mod_cast (by omega : f < 4503599627370496)
    have e : (2 : ℝ) ^ (-1022 : ℤ) = 4503599627370496 * 2 ^ (-1074 : ℤ) := by
      rw [show (-1022 : ℤ) = 52 + (-1074) by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [Nat.cast_ofNat, e]
    have h : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-1074 : ℤ) = c at h ⊢
    exact mul_lt_mul_of_pos_right hf' h
  · simp only [ite_true]
    rw [Model.Dyadic.toReal_mk]
    simp only [Nat.cast_zero, mul_zero, zero_mul, abs_zero]
    positivity

/-- The fields of a binary64 word, read off its number: sign `w / 2^31`, biased exponent
`w / 2^23 % 2048`, fraction `w % 2^23`. -/
theorem fields_of_word (x : Model fmt) :
    x.signBit = decide (x.bits.toNat / 2 ^ 63 = 1) ∧ x.expField = x.bits.toNat / 2 ^ 52 % 2048 ∧
      x.fracField = x.bits.toNat % 2 ^ 52 := by
  have hlt : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [Model.signBit_eq_msb, BitVec.msb_eq_decide]
    simp only [show fmt.bitWidth = 64 by decide]
    by_cases h : 2 ^ 63 ≤ x.bits.toNat
    · simp only [h, decide_true]; symm; simp only [decide_eq_true_eq]; omega
    · simp only [h, decide_false]; symm; simp only [decide_eq_false_iff_not]; omega
  · unfold Model.expField FloatFormat.expAllOnes FloatFormat.ofWordNat
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.expAllOnesNat fmt)).toNat = 2 ^ 11 - 1 := by
      decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, show fmt.fracWidth = 52 by decide, Nat.shiftRight_eq_div_pow]
  · unfold Model.fracField FloatFormat.fracMask FloatFormat.ofWordNat
    rw [BitVec.toNat_and]
    have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.fracMaskNat fmt)).toNat = 2 ^ 52 - 1 := by
      decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]

/-- A finite word with a nonzero exponent field, decoded from its number. -/
theorem val_of_word (x : Binary64) (hfin : ExecFloat.Binary.isFinite x = true)
    (he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0) :
    val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then -1 else 1) *
      ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hv : val x = m.toReal := by rw [← hm]; rfl
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  obtain ⟨hs, hE, hF⟩ := fields_of_word m
  rw [hb] at he ⊢
  rw [hv, model_toReal_normal m hfin' (by rw [hE]; exact he), hs, hE, hF]
  by_cases h : m.bits.toNat / 2 ^ 63 = 1 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]


set_option maxRecDepth 8000 in
/-- The two low bits of a binary64 word that holds an integer of `[2^52, 2^53)`: the integer
minus `2^52`. -/
theorem toNatBits_int (t : Binary64) (hfin : ExecFloat.Binary.isFinite t = true) (n : ℤ)
    (ht : val t = n) (hlo : 4503599627370496 ≤ n) (hhi : n < 9007199254740992) :
    (ExecFloat.Binary.toNatBits t : ℤ) % 4503599627370496 = n - 4503599627370496 := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel t = m := ⟨_, rfl⟩
  have hv : m.toReal = n := by rw [← hm]; exact ht
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have hb : ExecFloat.Binary.toNatBits t = m.bits.toNat := by rw [← hm]; rfl
  rw [hb]
  have hn : (4503599627370496 : ℝ) ≤ n := by exact_mod_cast hlo
  have hn' : (n : ℝ) < 9007199254740992 := by exact_mod_cast hhi
  by_cases he : m.expField = 0
  · have := model_abs_toReal_lt_of_expField_eq_zero m he
    rw [hv] at this
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [abs_of_pos (by linarith)]; linarith
    linarith
  have hd := model_toReal_normal m hfin' he
  rw [hv] at hd
  have hf := fracField_lt m
  -- the sign is positive
  have hs : m.signBit = false := by
    cases hsb : m.signBit
    · rfl
    · rw [hsb] at hd; simp only [ite_true] at hd
      have : (0 : ℝ) ≤ ((2 ^ 52 + m.fracField : ℕ) : ℝ) * 2 ^ ((m.expField : ℤ) - 1075) := by
        positivity
      linarith
  rw [hs] at hd
  simp only [Bool.false_eq_true, ite_false, one_mul] at hd
  -- the exponent is 1075
  have hF : (4503599627370496 : ℝ) ≤ ((2 ^ 52 + m.fracField : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 4503599627370496 ≤ 2 ^ 52 + m.fracField)
  have hF' : ((2 ^ 52 + m.fracField : ℕ) : ℝ) < 9007199254740992 := by
    exact_mod_cast (by omega : 2 ^ 52 + m.fracField < 9007199254740992)
  have hE : (m.expField : ℤ) - 1075 = 0 := by
    generalize (m.expField : ℤ) - 1075 = E at hd
    generalize ((2 ^ 52 + m.fracField : ℕ) : ℝ) = F at hd hF hF'
    rcases lt_trichotomy E 0 with h | h | h
    · have h1 : (2 : ℝ) ^ E ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ F)
      linarith
    · exact h
    · have h1 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ F)
      linarith
  rw [hE, zpow_zero, mul_one] at hd
  have hnf : n = 2 ^ 52 + m.fracField := by exact_mod_cast hd
  -- the low bit of the word is the low bit of the fraction field
  have hfr : m.fracField = m.bits.toNat % 2 ^ 52 := by
    unfold Model.fracField FloatFormat.fracMask FloatFormat.ofWordNat
    rw [BitVec.toNat_and]
    have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.fracMaskNat fmt)).toNat = 2 ^ 52 - 1 := by
      decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  rw [hnf, hfr]
  push_cast
  omega


end Mathri.F64
