/-
Decoding a binary32 word: the real value of a finite word from its sign, exponent and fraction
fields, and the low bit of a word that holds an integer of the binade `[2^23, 2^24)`.
-/
module

public import Mathri.F32.Grid

@[expose] public section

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
/-- The two low bits of a binary32 word that holds an integer of `[2^23, 2^24)` are those of the
integer. -/
theorem toNatBits_mod_four (t : Binary32) (hfin : ExecFloat.Binary.isFinite t = true) (n : ℤ)
    (ht : val t = n) (hlo : 8388608 ≤ n) (hhi : n < 16777216) :
    (ExecFloat.Binary.toNatBits t : ℤ) % 4 = n % 4 := by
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

set_option maxRecDepth 8000 in
/-- The low bit of a binary32 word that holds an integer of `[2^23, 2^24)` is its parity. -/
theorem toNatBits_mod_two (t : Binary32) (hfin : ExecFloat.Binary.isFinite t = true) (n : ℤ)
    (ht : val t = n) (hlo : 8388608 ≤ n) (hhi : n < 16777216) :
    (ExecFloat.Binary.toNatBits t : ℤ) % 2 = n % 2 := by
  have := toNatBits_mod_four t hfin n ht hlo hhi
  omega

/-- The fields of a binary32 word, read off its number: sign `w / 2^31`, biased exponent
`w / 2^23 % 256`, fraction `w % 2^23`. -/
theorem fields_of_word (x : Model fmt) :
    x.signBit = decide (x.bits.toNat / 2 ^ 31 = 1) ∧ x.expField = x.bits.toNat / 2 ^ 23 % 256 ∧
      x.fracField = x.bits.toNat % 2 ^ 23 := by
  have hlt : x.bits.toNat < 2 ^ 32 := x.bits.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [Model.signBit_eq_msb, BitVec.msb_eq_decide]
    simp only [show fmt.bitWidth = 32 by decide]
    by_cases h : 2 ^ 31 ≤ x.bits.toNat
    · simp only [h, decide_true]; symm; simp only [decide_eq_true_eq]; omega
    · simp only [h, decide_false]; symm; simp only [decide_eq_false_iff_not]; omega
  · unfold Model.expField FloatFormat.expAllOnes FloatFormat.ofWordNat
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.expAllOnesNat fmt)).toNat = 2 ^ 8 - 1 := by
      decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, show fmt.fracWidth = 23 by decide, Nat.shiftRight_eq_div_pow]
  · unfold Model.fracField FloatFormat.fracMask FloatFormat.ofWordNat
    rw [BitVec.toNat_and]
    have hm : (BitVec.ofNat fmt.bitWidth (FloatFormat.fracMaskNat fmt)).toNat = 2 ^ 23 - 1 := by
      decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]

/-- A finite word with a nonzero exponent field, decoded from its number. -/
theorem val_of_word (x : Binary32) (hfin : ExecFloat.Binary.isFinite x = true)
    (he : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0) :
    val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then -1 else 1) *
      ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hv : val x = m.toReal := by rw [← hm]; rfl
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  obtain ⟨hs, hE, hF⟩ := fields_of_word m
  rw [hb] at he ⊢
  rw [hv, model_toReal_normal m hfin' (by rw [hE]; exact he), hs, hE, hF]
  by_cases h : m.bits.toNat / 2 ^ 31 = 1 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- A word with a zero exponent field is a subnormal or a zero. -/
theorem model_toReal_sub (x : Model fmt) (he : x.expField = 0) :
    x.toReal = (if x.signBit then -1 else 1) * (x.fracField : ℝ) * (2 : ℝ) ^ (-149 : ℤ) := by
  have h255 : fmt.expAllOnesNat = 255 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -149 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h255, he]; simp
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
  cases hz : (x.fracField == 0)
  · simp only [Bool.false_eq_true, ite_false]
    rw [Model.Dyadic.toReal_mk]
    simp [bpow, binaryRadix, Radix.toReal]
  · have : x.fracField = 0 := by simpa using hz
    simp only [ite_true, this]
    rw [Model.Dyadic.toReal_mk]
    simp

/-- The value of a word with a zero exponent field. -/
theorem val_of_word_sub (x : Binary32) (he : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0) :
    val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then -1 else 1) *
      ((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) * (2 : ℝ) ^ (-149 : ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hv : val x = m.toReal := by rw [← hm]; rfl
  obtain ⟨hs, hE, hF⟩ := fields_of_word m
  rw [hb] at he ⊢
  rw [hv, model_toReal_sub m (by rw [hE]; exact he), hs, hF]
  by_cases h : m.bits.toNat / 2 ^ 31 = 1 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- A finite word does not have the all-ones exponent field. -/
theorem expField_ne_255 (x : Binary32) (hfin : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 255 := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have henc : fmt.encoding = .ieee := by decide
  have : m.expField ≠ 255 := by
    have : (2 : ℕ) ^ fmt.expWidth - 1 = 255 := by decide
    simpa [Model.isFinite, henc, Model.IEEE.isFinite, FloatFormat.expAllOnesNat, this] using hfin'
  rw [hb, ← (fields_of_word m).2.1]; exact this

/-- A word is finite exactly when its exponent field is not all ones. -/
theorem fin_iff_word (x : Binary32) :
    ExecFloat.Binary.isFinite x = true ↔ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 255 := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hf : ExecFloat.Binary.isFinite x = m.isFinite := by rw [← hm]; rfl
  have henc : fmt.encoding = .ieee := by decide
  have h255 : (2 : ℕ) ^ fmt.expWidth - 1 = 255 := by decide
  rw [hf, hb, ← (fields_of_word m).2.1]
  simp [Model.isFinite, henc, Model.IEEE.isFinite, FloatFormat.expAllOnesNat, h255]

set_option maxRecDepth 4000 in
/-- Every finite binary32 value is below `2^128` in magnitude. -/
theorem abs_val_lt (x : Binary32) (hfin : ExecFloat.Binary.isFinite x = true) :
    |val x| < 2 ^ (128 : ℤ) := by
  by_cases h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have he0 : m.expField = 0 := (fields_of_word m).2.1.trans (hb ▸ h0)
    have h1 := model_abs_toReal_lt_of_expField_eq_zero m he0
    have hv : val x = m.toReal := by rw [← hm]; rfl
    rw [hv]; exact h1.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have h255 := expField_ne_255 x hfin
  rw [val_of_word x hfin h0, abs_mul, abs_mul]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  have hm : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
    have : ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 24)
  rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity)]
  have he : (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ 104 := by omega
  calc ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150)
      < 2 ^ 24 * 2 ^ (104 : ℤ) :=
        mul_lt_mul hm (zpow_le_zpow_right₀ (by norm_num) he) (by positivity) (by positivity)
    _ = 2 ^ (128 : ℤ) := by norm_num

/-- Clearing bit 31 by `xor` with itself. -/
private theorem xor_sign_shift (a : ℕ) : a ^^^ ((a >>> 31) <<< 31) = a % 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases h : 31 ≤ i
  · simp [h, show ¬ i < 31 by omega, show 31 + (i - 31) = i by omega]
  · simp [h, show i < 31 by omega]

/-- The word of `|x|` is the word of `x` with the sign bit cleared. -/
theorem toNatBits_abs32 (x : Binary32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have e1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) =
      (Model.abs (ExecFloat.Binary.toModel x)).toNatBits := by
    rw [← ExecFloat.Binary.toModel_abs]; rfl
  have e2 : ExecFloat.Binary.toNatBits x = (ExecFloat.Binary.toModel x).toNatBits := rfl
  rw [e1, e2, ← KernelPath.abs_eq_spec]
  generalize (ExecFloat.Binary.toModel x).toNatBits = a
  unfold KernelPath.abs KernelPath.copySign
  have hs : KernelPath.signedZero FloatFormat.binary32 = 1 := by decide
  have hp : KernelPath.signPos FloatFormat.binary32 = 31 := by decide
  change Nat.xor a (Nat.shiftLeft (Nat.mul (Nat.sub 1 (Nat.sub 1 (Nat.add
    (Nat.land a (KernelPath.magnitudeMask FloatFormat.binary32))
    (KernelPath.signedZero FloatFormat.binary32))))
    (Nat.xor (Nat.shiftRight a (KernelPath.signPos FloatFormat.binary32))
      (Nat.shiftRight 0 (KernelPath.signPos FloatFormat.binary32))))
    (KernelPath.signPos FloatFormat.binary32)) = _
  rw [hs, hp]
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.xor_eq, Nat.shiftLeft_eq', Nat.shiftRight_eq',
    Nat.zero_shiftRight, Nat.xor_zero]
  rw [show 1 - (1 - (a.land (KernelPath.magnitudeMask FloatFormat.binary32) + 1)) = 1 by omega,
    one_mul]
  exact xor_sign_shift a

/-- A word with a zero exponent field and a nonzero fraction field (subnormal) is not zero. -/
theorem model_toReal_ne_zero_of_subnormal (x : Model fmt) (he : x.expField = 0)
    (hf0 : x.fracField ≠ 0) : x.toReal ≠ 0 := by
  have h255 : fmt.expAllOnesNat = 255 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -149 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h255, he]; simp
  have hz : (x.fracField == 0) = false := by simpa using hf0
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true, hz]
  rw [Model.Dyadic.toReal_mk]
  simp only [bpow, binaryRadix, Radix.toReal]
  have : (x.fracField : ℝ) ≠ 0 := by exact_mod_cast hf0
  have hs : (if x.signBit = true then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  exact mul_ne_zero (mul_ne_zero hs this) (zpow_ne_zero _ (by norm_num))

/-- A finite word other than the two zeros has a nonzero value. -/
theorem val_ne_zero_of_word {x : Binary32} (hfin : ExecFloat.Binary.isFinite x = true)
    (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0) : val x ≠ 0 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  by_cases hn : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have hv : val x = m.toReal := by rw [← hm]; rfl
    obtain ⟨-, hE, hF⟩ := fields_of_word m
    rw [hb] at hn h0 hw
    rw [hv]
    exact model_toReal_ne_zero_of_subnormal _ (by rw [hE]; omega) (by rw [hF]; omega)
  · rw [val_of_word x hfin hn]
    have hs : (if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1) ≠ 0 := by
      split_ifs <;> norm_num
    exact mul_ne_zero (mul_ne_zero hs (by positivity)) (zpow_ne_zero _ (by norm_num))

/-! ## Sign-bit operations on words

Proved bit by bit, so that no proof rests on `bv_decide`'s native evaluation. -/

private theorem getElem_sign32 (i : Nat) (hi : i < 32) : (0x80000000#32)[i] = decide (i = 31) := by
  rw [BitVec.getElem_eq_testBit_toNat]; show Nat.testBit (2 ^ 31) i = _
  rw [Nat.testBit_two_pow]; exact decide_eq_decide.mpr eq_comm

private theorem getElem_mag32 (i : Nat) (hi : i < 32) : (0x7fffffff#32)[i] = decide (i < 31) := by
  rw [BitVec.getElem_eq_testBit_toNat]; show Nat.testBit (2 ^ 31 - 1) i = _
  rw [Nat.testBit_two_pow_sub_one]

/-- Setting the sign bit of a magnitude flips it. -/
theorem magAnd_or_sign (w : BitVec 32) : (w &&& 0x7fffffff#32) ||| 0x80000000#32 =
    (w &&& 0x7fffffff#32) ^^^ 0x80000000#32 := by
  ext i hi
  rw [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and, getElem_sign32 i hi,
    getElem_mag32 i hi]
  by_cases h : i = 31
  · subst h; simp
  · simp [h]

/-- Flipping the sign bit of a word below `2^31` adds `2^31`. -/
theorem xor_sign_eq_add (M : BitVec 32) (hM : M.toNat < 2 ^ 31) :
    M ^^^ 0x80000000#32 = M + 0x80000000#32 := by
  have m31 : M[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]; exact Nat.testBit_lt_two_pow hM
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · ext i hi
    rw [BitVec.getElem_or, BitVec.getElem_xor, getElem_sign32 i hi]
    by_cases h : i = 31
    · subst h; simp [m31]
    · simp [h]
  · ext i hi
    rw [BitVec.getElem_and, getElem_sign32 i hi]
    by_cases h : i = 31
    · subst h; simp [m31]
    · simp [h]

/-! ## Words from fields -/

theorem toNatBits_ofNatBits32 (w : ℕ) (hw : w < 2 ^ 32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) w hw

/-- The value of a normal word `s·2^31 + E·2^23 + F` (`0 < E < 255`, `F < 2^23`). -/
theorem val32_ofNatBits_normal (s : Bool) (E F : ℕ) (hE0 : 0 < E) (hE : E < 255) (hF : F < 2 ^ 23) :
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 31 else 0) + E * 2 ^ 23 + F) : Binary32) = true ∧
      val (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 31 else 0) + E * 2 ^ 23 + F) : Binary32) =
        (if s then -1 else 1) * ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150) := by
  set w := (if s then 2 ^ 31 else 0) + E * 2 ^ 23 + F with hw
  have hlt : w < 2 ^ 32 := by rw [hw]; split_ifs <;> omega
  have e : w = F + 2 ^ 23 * ((if s then 256 else 0) + E) := by rw [hw]; split_ifs <;> ring
  have hexp : w / 2 ^ 23 % 256 = E := by
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hF, Nat.zero_add]
    split_ifs <;> omega
  have hfrac : w % 2 ^ 23 = F := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hF]
  have hsgn : (w / 2 ^ 31 = 1) ↔ s = true := by rw [hw]; cases s <;> simp <;> omega
  have hb := toNatBits_ofNatBits32 w hlt
  have hfin : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits w : Binary32) = true :=
    (fin_iff_word _).2 (by rw [hb, hexp]; omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [hb, hexp]; omega), hb, hexp, hfrac]
  simp only [show (w / 2 ^ 31 = 1) = (s = true) from propext hsgn]

end Mathri.F32
