/-
Decoding a binary32 word: the real value of a finite word from its sign, exponent and fraction
fields, and the low bit of a word that holds an integer of the binade `[2^23, 2^24)`.
-/
import Mathri.F32.Grid

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

set_option linter.deprecated false
set_option linter.constructorNameAsVariable false

theorem fmt_ieee : fmt.isIEEE = true := by decide

/-- A finite word with a nonzero exponent field is a normal number. -/
theorem model_toReal_normal (x : Model fmt) (hfin : x.isFinite = true) (he : x.expField ≠ 0) :
    x.toReal = (if x.signBit then -1 else 1) * ((2 ^ 23 + x.fracField : ℕ) : ℝ) *
      (2 : ℝ) ^ ((x.expField : ℤ) - 150) := by
  have henc : fmt.encoding = .ieee := by decide
  have hfin' : x.expField ≠ 255 := by
    have : (2 : ℕ) ^ fmt.expWidth - 1 = 255 := by decide
    simpa [Model.isFinite, henc, Model.IEEE.isFinite, FloatFormat.expAllOnesNat, this] using hfin
  have h255 : fmt.expAllOnesNat = 255 := by decide
  have hoff : fmt.ieeeNormalMantissaExpOffset = 150 := by decide
  have hp2 : Model.pow2 fmt.fracWidth = 2 ^ 23 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp [Model.IEEE.isNaN, Model.IEEE.isInfinite, h255, hfin']
  simp only [hc, he, hoff, hp2, Bool.false_eq_true, ite_false, beq_iff_eq]
  rw [Model.Dyadic.toReal_mk]
  simp [bpow, binaryRadix, Radix.toReal]

/-- The fraction field has 23 bits. -/
theorem fracField_lt (x : Model fmt) : x.fracField < 2 ^ 23 := by
  unfold Model.fracField FloatFormat.fracMask FloatFormat.ofWordNat
  rw [BitVec.toNat_and]
  have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.fracMaskNat fmt)).toNat = 2 ^ 23 - 1 := by
    decide
  rw [hm]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

/-- A word with a zero exponent field (zero or subnormal) is below `2^-126` in magnitude. -/
theorem model_abs_toReal_lt_of_expField_eq_zero (x : Model fmt) (he : x.expField = 0) :
    |x.toReal| < 2 ^ (-126 : ℤ) := by
  have h255 : fmt.expAllOnesNat = 255 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -149 := by decide
  have hf : x.fracField < 2 ^ 23 := fracField_lt x
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h255, he]; simp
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
    have hf' : (f : ℝ) < 8388608 := by exact_mod_cast (by omega : f < 8388608)
    have e : (2 : ℝ) ^ (-126 : ℤ) = 8388608 * 2 ^ (-149 : ℤ) := by
      rw [show (-126 : ℤ) = 23 + (-149) by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [Nat.cast_ofNat, e]
    have h : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-149 : ℤ) = c at h ⊢
    exact mul_lt_mul_of_pos_right hf' h
  · simp only [ite_true]
    rw [Model.Dyadic.toReal_mk]
    simp only [Nat.cast_zero, mul_zero, zero_mul, abs_zero]
    positivity

/-- Flipping bit 31 of a word is IEEE negation. -/
theorem ofNatBits_xor_sign (y : Binary32) :
    (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) ^^^ 0x80000000#32).toNat) : Binary32) = -y := by
  apply Configured.Family.toModel_injective
  change Model.ofNatBits _ = ExecFloat.Binary.toModel (-y)
  rw [ExecFloat.Binary.toModel_neg]
  have hs : fmt.supportsSignedZero = true := by decide
  have hb : ExecFloat.Binary.toNatBits y = (ExecFloat.Binary.toModel y).bits.toNat := rfl
  rw [hb]
  generalize ExecFloat.Binary.toModel y = m
  simp only [Model.neg, Model.toggleSign, Model.ofNatBits]
  congr 1
  obtain ⟨b⟩ := m
  have key : ∀ c : BitVec 32, BitVec.ofNat 32
      (BitVec.ofNat 32 (BitVec.ofNat 32 c.toNat ^^^ 0x80000000#32).toNat).toNat =
      c ^^^ BitVec.ofNat 32 (2 ^ 31) := by
    intro c; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  exact key b

set_option maxRecDepth 8000 in
/-- The low bit of a binary32 word that holds an integer of `[2^23, 2^24)` is its parity. -/
theorem toNatBits_mod_two (t : Binary32) (hfin : ExecFloat.Binary.isFinite t = true) (n : ℤ)
    (ht : val t = n) (hlo : 8388608 ≤ n) (hhi : n < 16777216) :
    (ExecFloat.Binary.toNatBits t : ℤ) % 2 = n % 2 := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel t = m := ⟨_, rfl⟩
  have hv : m.toReal = n := by rw [← hm]; exact ht
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have hb : ExecFloat.Binary.toNatBits t = m.bits.toNat := by rw [← hm]; rfl
  rw [hb]
  have hn : (8388608 : ℝ) ≤ n := by exact_mod_cast hlo
  have hn' : (n : ℝ) < 16777216 := by exact_mod_cast hhi
  by_cases he : m.expField = 0
  · have := model_abs_toReal_lt_of_expField_eq_zero m he
    rw [hv] at this
    have h1 : (2 : ℝ) ^ (-126 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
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
      have : (0 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) * 2 ^ ((m.expField : ℤ) - 150) := by
        positivity
      linarith
  rw [hs] at hd
  simp only [Bool.false_eq_true, ite_false, one_mul] at hd
  -- the exponent is 150
  have hF : (8388608 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8388608 ≤ 2 ^ 23 + m.fracField)
  have hF' : ((2 ^ 23 + m.fracField : ℕ) : ℝ) < 16777216 := by
    exact_mod_cast (by omega : 2 ^ 23 + m.fracField < 16777216)
  have hE : (m.expField : ℤ) - 150 = 0 := by
    generalize (m.expField : ℤ) - 150 = E at hd
    generalize ((2 ^ 23 + m.fracField : ℕ) : ℝ) = F at hd hF hF'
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
  have hnf : n = 2 ^ 23 + m.fracField := by exact_mod_cast hd
  -- the low bit of the word is the low bit of the fraction field
  have hfr : m.fracField = m.bits.toNat % 2 ^ 23 := by
    unfold Model.fracField FloatFormat.fracMask FloatFormat.ofWordNat
    rw [BitVec.toNat_and]
    have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.fracMaskNat fmt)).toNat = 2 ^ 23 - 1 := by
      decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  rw [hnf, hfr]
  omega

end Mathri.F32
