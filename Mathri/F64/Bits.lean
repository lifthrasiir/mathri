/-
Decoding a binary64 word, as `Mathri.F32.Bits` does for binary32: the real value of a finite word
from its fields, and the low bits of a word that holds an integer of the binade `[2^52, 2^53)`;
a word below `2^52` is `n·2^-1074` (`val_sub_word`).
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

/-- A word with a zero exponent field and a nonzero fraction field (subnormal) is not zero. -/
theorem model_toReal_ne_zero_of_subnormal (x : Model fmt) (he : x.expField = 0)
    (hf0 : x.fracField ≠ 0) : x.toReal ≠ 0 := by
  have h2047 : fmt.expAllOnesNat = 2047 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -1074 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h2047, he]; simp
  have hz : (x.fracField == 0) = false := by simpa using hf0
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true, hz]
  rw [Model.Dyadic.toReal_mk]
  simp only [bpow, binaryRadix, Radix.toReal]
  have : (x.fracField : ℝ) ≠ 0 := by exact_mod_cast hf0
  have hs : (if x.signBit = true then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  exact mul_ne_zero (mul_ne_zero hs this) (zpow_ne_zero _ (by norm_num))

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


theorem toNatBits_lt64 (x : Binary64) : ExecFloat.Binary.toNatBits x < 2 ^ 64 :=
  (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

/-- A word is finite exactly when its exponent field is not all ones. -/
theorem fin_iff_word64 (x : Binary64) :
    ExecFloat.Binary.isFinite x = true ↔ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 2047 := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hf : ExecFloat.Binary.isFinite x = m.isFinite := by rw [← hm]; rfl
  have henc : fmt.encoding = .ieee := by decide
  have h2047 : (2 : ℕ) ^ fmt.expWidth - 1 = 2047 := by decide
  rw [hf, hb, ← (fields_of_word m).2.1]
  simp [Model.isFinite, henc, Model.IEEE.isFinite, FloatFormat.expAllOnesNat, h2047]

/-- Two normalized significands times powers of two are equal only with equal exponents. -/
theorem exp_eq_of_normalized {a b : ℝ} {D E : ℤ} (ha : 4503599627370496 ≤ a) (ha' : a < 9007199254740992)
    (hb : 4503599627370496 ≤ b) (hb' : b < 9007199254740992) (h : a * 2 ^ D = b * 2 ^ E) : D = E := by
  have key : ∀ {a b : ℝ} {D E : ℤ}, 4503599627370496 ≤ a → a < 9007199254740992 →
      4503599627370496 ≤ b → b < 9007199254740992 → a * 2 ^ D = b * 2 ^ E → ¬ D < E := by
    intro a b D E ha ha' hb hb' h hlt
    have e : a = b * 2 ^ (E - D) := by
      rw [zpow_sub₀ (by norm_num), ← mul_div_assoc, ← h, mul_div_assoc, div_self (by positivity),
        mul_one]
    have h2 : (2 : ℝ) ≤ 2 ^ (E - D) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ E - D by omega)
      simpa using this
    nlinarith
  rcases lt_trichotomy D E with hlt | heq | hgt
  · exact absurd hlt (key ha ha' hb hb' h)
  · exact heq
  · exact absurd hgt (key hb hb' ha ha' h.symm)

set_option maxRecDepth 8000 in
/-- The fraction bits of a positive normal binary64 number `n·2^E`, `2^52 ≤ n < 2^53`: `n - 2^52`. -/
theorem toNatBits_mod_normal (t : Binary64) (hfin : ExecFloat.Binary.isFinite t = true) (n E : ℤ)
    (ht : val t = n * 2 ^ E) (hlo : 4503599627370496 ≤ n) (hhi : n < 9007199254740992)
    (hE : -1074 ≤ E) :
    (ExecFloat.Binary.toNatBits t : ℤ) % 4503599627370496 = n - 4503599627370496 := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel t = m := ⟨_, rfl⟩
  have hv : m.toReal = n * 2 ^ E := by rw [← hm]; exact ht
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have hb : ExecFloat.Binary.toNatBits t = m.bits.toNat := by rw [← hm]; rfl
  rw [hb]
  have hn : (4503599627370496 : ℝ) ≤ n := by exact_mod_cast hlo
  have hn' : (n : ℝ) < 9007199254740992 := by exact_mod_cast hhi
  have hpE : (0 : ℝ) < 2 ^ E := by positivity
  by_cases he : m.expField = 0
  · have := model_abs_toReal_lt_of_expField_eq_zero m he
    rw [hv] at this
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (n : ℝ) * 2 ^ E := by
      have : (2 : ℝ) ^ (-1022 : ℤ) = 4503599627370496 * 2 ^ (-1074 : ℤ) := by
        rw [show (-1022 : ℤ) = 52 + (-1074) by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [this]
      exact mul_le_mul hn (zpow_le_zpow_right₀ (by norm_num) hE) (by positivity) (by linarith)
    rw [abs_of_pos (by positivity)] at this
    linarith
  have hd := model_toReal_normal m hfin' he
  rw [hv] at hd
  have hf := fracField_lt m
  have hs : m.signBit = false := by
    cases hsb : m.signBit
    · rfl
    · rw [hsb] at hd; simp only [ite_true] at hd
      have : (0 : ℝ) ≤ ((2 ^ 52 + m.fracField : ℕ) : ℝ) * 2 ^ ((m.expField : ℤ) - 1075) := by
        positivity
      have : (0 : ℝ) < (n : ℝ) * 2 ^ E := by positivity
      linarith
  rw [hs] at hd
  simp only [Bool.false_eq_true, ite_false, one_mul] at hd
  have hF : (4503599627370496 : ℝ) ≤ ((2 ^ 52 + m.fracField : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 4503599627370496 ≤ 2 ^ 52 + m.fracField)
  have hF' : ((2 ^ 52 + m.fracField : ℕ) : ℝ) < 9007199254740992 := by
    exact_mod_cast (by omega : 2 ^ 52 + m.fracField < 9007199254740992)
  have hE' := exp_eq_of_normalized hn hn' hF hF' hd
  rw [← hE'] at hd
  have hnf : n = 2 ^ 52 + m.fracField := by
    have := mul_right_cancel₀ hpE.ne' hd
    exact_mod_cast this
  have hfr : m.fracField = m.bits.toNat % 2 ^ 52 := by
    unfold Model.fracField FloatFormat.fracMask FloatFormat.ofWordNat
    rw [BitVec.toNat_and]
    have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.fracMaskNat fmt)).toNat = 2 ^ 52 - 1 := by
      decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  rw [hnf, hfr]
  push_cast
  omega

/-- A nonnegative word with a zero exponent field: `n·2^-1074`. -/
theorem model_toReal_sub (x : Model fmt) (he : x.expField = 0) (hs : x.signBit = false) :
    x.toReal = (x.fracField : ℝ) * 2 ^ (-1074 : ℤ) := by
  have h2047 : fmt.expAllOnesNat = 2047 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -1074 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h2047, he]; simp
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
  cases hz : (x.fracField == 0)
  · simp only [Bool.false_eq_true, ite_false]
    rw [Model.Dyadic.toReal_mk]
    simp only [bpow, binaryRadix, Radix.toReal, hs, Bool.false_eq_true, ite_false, one_mul]
    norm_num
  · simp only [ite_true]
    rw [Model.Dyadic.toReal_mk]
    have : x.fracField = 0 := by simpa using hz
    simp [this]

/-- The word `n < 2^52`, zero or subnormal: `n·2^-1074`. -/
theorem val_sub_word {n : ℕ} (hn : n < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary64) = (n : ℝ) * 2 ^ (-1074 : ℤ) := by
  have ht : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits n : Binary64) = n :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) n
      (by rw [show fmt.bitWidth = 64 by decide]; omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, ht]; omega
  refine ⟨hf, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits n : Binary64) = m :=
    ⟨_, rfl⟩
  have hb : n = m.bits.toNat := by rw [← ht, ← hm]; rfl
  have hv : val (ExecFloat.Binary.ofNatBits n : Binary64) = m.toReal := by rw [← hm]; rfl
  obtain ⟨hs, hE, hF⟩ := fields_of_word m
  rw [hv, model_toReal_sub m (by rw [hE, ← hb]; omega) (by rw [hs, ← hb]; simp; omega), hF, ← hb,
    Nat.mod_eq_of_lt hn]

end Mathri.F64
