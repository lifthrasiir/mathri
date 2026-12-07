/-
The correctly rounded `πx` of a binary64 `x` below `2^-60` in magnitude: the model of the integer
path of `sinpi` (and `tanpi`) there.

With `|x| = m·2^(E-1075)` (`E` the exponent field, `1` for subnormals) and `C = ⌊π·2^126⌋`, the
product `P = m·C` has at most 181 bits, and `v = (2P + 1)·2^(E-1202)` is within `2^-126·π|x|` of
`π|x|`. Its numerator is odd, so `v` is never halfway between binary64 neighbors, and rounding it to
nearest takes the top bits of `P` alone: with `R = ⌊P/2^125⌋` and `k ∈ {0, 1, 2}` the number of
the bits `2^179`, `2^180` that `P` reaches, the word of `RN(v)` is
`(E - 1 + k)·2^52 + ⌊(R + 2^k)/2^(k+1)⌋` (`tinyWord`), subnormal results included. Under the axiom
`Mathri.TMD.pix_tmd`, `RN(v) = RN(π|x|)`.
-/
import Mathri.Sin.F64.CR.AccOut
import Mathri.F64.Bits
import Mathri.Real.PiBounds
import Mathri.Pi.F64.CR.TMD
import Mathri.Sin.F64.CR.AccRound
import Mathri.Sin.F64.Word

namespace Mathri.Pi

open Mathri.F64 Mathri.Sin FloatLib.Floats Formats.BinaryInterchange Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option linter.deprecated false
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 20000

/-! ## Words of small numbers -/

/-- A finite word with a zero exponent field is a subnormal or a zero. -/
theorem model_toReal_sub (x : Model fmt) (he : x.expField = 0) :
    x.toReal = (if x.signBit then -1 else 1) * (x.fracField : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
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
    simp [bpow, binaryRadix, Radix.toReal]
  · have : x.fracField = 0 := by simpa using hz
    simp only [ite_true, this]
    rw [Model.Dyadic.toReal_mk]
    simp

/-- The value of a word with a zero exponent field. -/
theorem val_of_word_sub (x : Binary64) (he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0) :
    val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then -1 else 1) *
      ((ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hv : val x = m.toReal := by rw [← hm]; rfl
  obtain ⟨hs, hE, hF⟩ := fields_of_word m
  rw [hb] at he ⊢
  rw [hv, model_toReal_sub m (by rw [hE]; exact he), hs, hF]
  by_cases h : m.bits.toNat / 2 ^ 63 = 1 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- The value of the word `s·2^63 + F·2^52 + M` for a significand `M ≤ 2^53` that is normal
(`M ≥ 2^52`) unless `F = 0`: `±M·2^(F-1074)`. -/
theorem val_ofNatBits_grid (s : Bool) (F M : ℕ) (hM : M ≤ 2 ^ 53) (hF : F + 2 < 2047)
    (hFM : F = 0 ∨ 2 ^ 52 ≤ M) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + F * 2 ^ 52 + M) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + F * 2 ^ 52 + M) : Binary64) =
        (if s then -1 else 1) * (M : ℝ) * (2 : ℝ) ^ ((F : ℤ) - 1074) := by
  rcases Nat.lt_or_ge M (2 ^ 52) with h1 | h1
  · -- subnormal
    have hF0 : F = 0 := by omega
    subst hF0
    set w := (if s then 2 ^ 63 else 0) + 0 * 2 ^ 52 + M with hw
    have hlt : w < 2 ^ 64 := by rw [hw]; split_ifs <;> omega
    have hexp : w / 2 ^ 52 % 2048 = 0 := by rw [hw]; split_ifs <;> omega
    have hfin := fin_ofNatBits w hlt (by omega)
    refine ⟨hfin, ?_⟩
    rw [val_of_word_sub _ (by rw [toNatBits_ofNatBits64 w hlt]; exact hexp), toNatBits_ofNatBits64 w hlt]
    have hfr : w % 2 ^ 52 = M := by rw [hw]; split_ifs <;> omega
    have hsg : (w / 2 ^ 63 = 1) ↔ s = true := by rw [hw]; cases s <;> simp <;> omega
    rw [hfr]
    simp only [show (w / 2 ^ 63 = 1) = (s = true) from propext hsg]
    norm_num
  rcases Nat.lt_or_ge M (2 ^ 53) with h2 | h2
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (F + 1) (M - 2 ^ 52) (by omega) (by omega) (by omega)
    rw [show (if s then 2 ^ 63 else 0) + F * 2 ^ 52 + M =
      (if s then 2 ^ 63 else 0) + (F + 1) * 2 ^ 52 + (M - 2 ^ 52) by split_ifs <;> omega]
    refine ⟨hf, ?_⟩
    rw [hv, show 2 ^ 52 + (M - 2 ^ 52) = M by omega]
    congr 2; push_cast; ring
  · have hM' : M = 2 ^ 53 := by omega
    subst hM'
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (F + 2) 0 (by omega) (by omega) (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + F * 2 ^ 52 + 2 ^ 53 =
      (if s then 2 ^ 63 else 0) + (F + 2) * 2 ^ 52 + 0 by split_ifs <;> omega]
    refine ⟨hf, ?_⟩
    rw [hv]
    have e : ((F + 2 : ℕ) : ℤ) - 1075 = ((F : ℤ) - 1074) + 1 := by push_cast; ring
    rw [e, zpow_add₀ (by norm_num)]
    push_cast; ring

/-! ## The model -/

/-- `⌊π·2^126⌋`. -/
def piC : ℕ := 267257146016241686964920093290467695825

theorem piC_bounds : (piC : ℝ) ≤ Real.pi * 2 ^ 126 ∧ Real.pi * 2 ^ 126 < piC + 1 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  unfold piC
  push_cast at h1 h2
  have e1 : (267257146016241686964920093290467695825 : ℝ) ≤
      (5420618905004357163313551884557751754721900482898837774377646313875002 / 2 ^ 230 : ℝ) * 2 ^ 126 := by
    norm_num
  have e2 : (5420618905004357163313551884557751754721900482898837774377646313875005 / 2 ^ 230 : ℝ) * 2 ^ 126 <
      267257146016241686964920093290467695825 + 1 := by
    norm_num
  have hp : (0 : ℝ) < 2 ^ 126 := by positivity
  push_cast
  constructor
  · exact e1.trans (mul_le_mul_of_nonneg_right h1.le hp.le)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2.le hp.le) e2

/-- The exponent field of the word `X`. -/
def tE (X : ℕ) : ℕ := X / 2 ^ 52 % 2048

/-- The integer significand of `|x|`. -/
def tM (X : ℕ) : ℕ := if tE X = 0 then X % 2 ^ 52 else X % 2 ^ 52 + 2 ^ 52

/-- The exponent of `|x| = tM·2^(tEE - 1075)`. -/
def tEE (X : ℕ) : ℕ := if tE X = 0 then 1 else tE X

/-- `⌊P/2^125⌋` for `P = m·⌊π·2^126⌋`. -/
def tR (X : ℕ) : ℕ := tM X * piC / 2 ^ 125

/-- How many of `2^179`, `2^180` the product reaches. -/
def tK (X : ℕ) : ℕ := (if 2 ^ 54 ≤ tR X then 1 else 0) + (if 2 ^ 55 ≤ tR X then 1 else 0)

/-- The word of `RN(πx)` below `2^-60`. -/
def tinyWord (X : ℕ) : ℕ :=
  X / 2 ^ 63 * 2 ^ 63 + (tEE X - 1 + tK X) * 2 ^ 52 + (tR X + 2 ^ tK X) / 2 ^ (tK X + 1)

/-! ## The rounding -/

/-- Rounding an odd numerator to nearest even never meets a tie. -/
theorem rsre_odd (P s : ℕ) (hs : 125 ≤ s ∧ s ≤ 127) :
    roundShiftRightEven (2 * P + 1) (s + 2) = (P + 2 ^ s) / 2 ^ (s + 1) := by
  rw [roundShiftRightEven_eq_guard_sticky _ _ (by omega), show s + 2 - 1 = s + 1 by omega,
    Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain h | h | h : s = 125 ∨ s = 126 ∨ s = 127 := by omega
  all_goals
    subst h
    norm_num only
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    split_ifs <;> omega

theorem tM_facts (X : ℕ) :
    tM X < 2 ^ 53 ∧ (tE X ≠ 0 → 2 ^ 52 ≤ tM X) ∧ (tE X = 0 → tM X < 2 ^ 52 ∧ tEE X = 1) ∧
      (tE X ≠ 0 → tEE X = tE X) := by
  unfold tM tEE
  split_ifs with h <;> omega

theorem piC_lo : 2 ^ 127 ≤ piC := by unfold piC; norm_num
theorem piC_hi : piC < 2 ^ 128 := by unfold piC; norm_num

/-- The dyadic `(2P + 1)·2^(E-1202)` rounds to `⌊(R + 2^k)/2^(k+1)⌋·2^(E - 1 + k - 1074)`, the
significand and exponent of a word. -/
theorem tiny_round {X : ℕ} (hE : tE X ≤ 962) :
    Model.roundAt fmt (((2 * (tM X * piC) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202)) =
        (((tR X + 2 ^ tK X) / 2 ^ (tK X + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (((tEE X - 1 + tK X : ℕ) : ℤ) - 1074) ∧
      (tR X + 2 ^ tK X) / 2 ^ (tK X + 1) ≤ 2 ^ 53 ∧ tEE X - 1 + tK X + 2 < 2047 ∧
      (tEE X - 1 + tK X = 0 ∨ 2 ^ 52 ≤ (tR X + 2 ^ tK X) / 2 ^ (tK X + 1)) := by
  obtain ⟨hm53, hn, hz, -⟩ := tM_facts X
  have hC1 := piC_lo
  have hC2 := piC_hi
  set m := tM X
  set P := m * piC with hP
  have hP1 : P < 2 ^ 181 := by
    have : m * piC < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul'' hm53 hC2
    rw [hP]; simpa using this
  have hEE1 : 1 ≤ tEE X := by unfold tEE; split_ifs <;> omega
  have hEE2 : tEE X ≤ 962 := by unfold tEE; split_ifs <;> omega
  have hd := Model.roundAt_dyadic_grid fmt (FloatLib.Numerics.Dyadic.mk false (2 * P + 1) ((tEE X : ℤ) - 1202))
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true, one_mul] at hd
  have hfw : (fmt.fracWidth : ℤ) = 52 := by decide
  have hms : fmt.minSubnormalExponent = -1074 := by decide
  rw [hfw, hms] at hd
  have hN0 : 2 * P + 1 ≠ 0 := by omega
  have hR : tR X = P / 2 ^ 125 := rfl
  have hK : tK X = (if 2 ^ 54 ≤ P / 2 ^ 125 then 1 else 0) + (if 2 ^ 55 ≤ P / 2 ^ 125 then 1 else 0) := by
    unfold tK; rw [hR]
  have hb : bpow binaryRadix = fun t : ℤ => (2 : ℝ) ^ t := by
    funext t; simp [bpow, binaryRadix, Radix.toReal]
  rw [hb] at hd
  simp only at hd
  rw [hR]
  -- the three binades: `k`, the target exponent, the shift `127 + k`
  have key : ∀ k : ℕ, k ≤ 2 → tK X = k →
      max (((2 * P + 1).log2 : ℤ) + ((tEE X : ℤ) - 1202) - 52) (-1074) = (tEE X : ℤ) - 1075 + k →
      Model.roundAt fmt (((2 * P + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202)) =
        (((P / 2 ^ 125 + 2 ^ k) / 2 ^ (k + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (((tEE X - 1 + k : ℕ) : ℤ) - 1074) := by
    intro k hk2 _ ht
    rw [hd, ht]
    unfold Model.roundMantissaAtExponentEven
    rw [if_pos (by omega), show ((tEE X : ℤ) - 1075 + k - ((tEE X : ℤ) - 1202)).toNat = (125 + k) + 2 by omega,
      rsre_odd P (125 + k) (by omega)]
    have e1 : (P + 2 ^ (125 + k)) / 2 ^ (125 + k + 1) = (P / 2 ^ 125 + 2 ^ k) / 2 ^ (k + 1) := by
      rw [← Nat.add_mul_div_left P (2 ^ k) (by positivity : 0 < 2 ^ 125), Nat.div_div_eq_div_mul,
        ← pow_add, ← pow_add, show 125 + (k + 1) = 125 + k + 1 by omega]
    have e2 : (tEE X : ℤ) - 1075 + k = ((tEE X - 1 + k : ℕ) : ℤ) - 1074 := by push_cast [hEE1]; omega
    rw [e1, e2]
  rcases (by omega : P < 2 ^ 179 ∨ (2 ^ 179 ≤ P ∧ P < 2 ^ 180) ∨ 2 ^ 180 ≤ P) with h | ⟨h1, h2⟩ | h
  · have hE0 : tE X = 0 := by
      by_contra h0
      have := hn h0
      have : 2 ^ 52 * 2 ^ 127 ≤ m * piC := Nat.mul_le_mul this hC1
      rw [← pow_add] at this
      omega
    have hE1 := (hz hE0).2
    have hL : (2 * P + 1).log2 < 180 := (Nat.log2_lt hN0).2 (by omega)
    have hk : tK X = 0 := by
      rw [hK]; split_ifs <;> omega
    have ht : max (((2 * P + 1).log2 : ℤ) + ((tEE X : ℤ) - 1202) - 52) (-1074) = (tEE X : ℤ) - 1075 + (0 : ℕ) := by
      rw [hE1, max_eq_right]
      · norm_num
      · have : ((2 * P + 1).log2 : ℤ) < 180 := by exact_mod_cast hL
        push_cast; linarith
    have k0 := key 0 (by norm_num) hk ht
    have hr : P / 2 ^ 125 < 2 ^ 54 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h)
    rw [hk]
    refine ⟨k0, ?_, ?_, Or.inl ?_⟩
    · clear_value P; clear hd key k0; norm_num; omega
    · rw [hE1]; norm_num
    · rw [hE1]
  · have hL1 : 180 ≤ (2 * P + 1).log2 := (Nat.le_log2 hN0).2 (by omega)
    have hL2 : (2 * P + 1).log2 < 181 := (Nat.log2_lt hN0).2 (by omega)
    have hr1 : 2 ^ 54 ≤ P / 2 ^ 125 := (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [← pow_add]; exact h1)
    have hr2 : P / 2 ^ 125 < 2 ^ 55 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h2)
    have hk : tK X = 1 := by rw [hK]; split_ifs <;> omega
    have ht : max (((2 * P + 1).log2 : ℤ) + ((tEE X : ℤ) - 1202) - 52) (-1074) = (tEE X : ℤ) - 1075 + (1 : ℕ) := by
      have : ((2 * P + 1).log2 : ℤ) = 180 := by
        have : (2 * P + 1).log2 = 180 := by omega
        exact_mod_cast this
      rw [this, max_eq_left]
      · push_cast; ring
      · have : (1 : ℤ) ≤ tEE X := by exact_mod_cast hEE1
        linarith
    have k0 := key 1 (by norm_num) hk ht
    rw [hk]
    refine ⟨k0, ?_, ?_, Or.inr ?_⟩
    · clear_value P; clear hd key k0; norm_num; omega
    · omega
    · clear_value P; clear hd key k0; norm_num; omega
  · have hL1 : 181 ≤ (2 * P + 1).log2 := (Nat.le_log2 hN0).2 (by omega)
    have hL2 : (2 * P + 1).log2 < 182 := (Nat.log2_lt hN0).2 (by omega)
    have hr1 : 2 ^ 55 ≤ P / 2 ^ 125 := (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [← pow_add]; exact h)
    have hr2 : P / 2 ^ 125 < 2 ^ 56 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hP1)
    have hk : tK X = 2 := by rw [hK]; split_ifs <;> omega
    have ht : max (((2 * P + 1).log2 : ℤ) + ((tEE X : ℤ) - 1202) - 52) (-1074) = (tEE X : ℤ) - 1075 + (2 : ℕ) := by
      have : ((2 * P + 1).log2 : ℤ) = 181 := by
        have : (2 * P + 1).log2 = 181 := by omega
        exact_mod_cast this
      rw [this, max_eq_left]
      · push_cast; ring
      · have : (1 : ℤ) ≤ tEE X := by exact_mod_cast hEE1
        linarith
    have k0 := key 2 (by norm_num) hk ht
    rw [hk]
    refine ⟨k0, ?_, ?_, Or.inr ?_⟩
    · clear_value P; clear hd key k0; norm_num; omega
    · omega
    · clear_value P; clear hd key k0; norm_num; omega

/-! ## The word and its value -/

/-- A finite `x` is `±tM·2^(tEE - 1075)`. -/
theorem val_tM {x : Binary64} (hx : Fin64 x) :
    val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then -1 else 1) *
      (tM (ExecFloat.Binary.toNatBits x) : ℝ) * (2 : ℝ) ^ ((tEE (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) := by
  set X := ExecFloat.Binary.toNatBits x
  unfold tM tEE tE
  by_cases h : X / 2 ^ 52 % 2048 = 0
  · simp only [h, ite_true]
    rw [val_of_word_sub x h]; norm_num; rfl
  · simp only [h, ite_false]
    rw [val_of_word x hx h, add_comm (2 ^ 52)]

/-- **The word `tinyWord`** is `±RN((2P + 1)·2^(E-1202))`. -/
theorem tinyWord_val {x : Binary64}
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits (tinyWord (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (tinyWord (ExecFloat.Binary.toNatBits x)) : Binary64) =
        (if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then -1 else 1) *
          Model.roundAt fmt (((2 * (tM (ExecFloat.Binary.toNatBits x) * piC) + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ ((tEE (ExecFloat.Binary.toNatBits x) : ℤ) - 1202)) := by
  set X := ExecFloat.Binary.toNatBits x
  have hw : X < 2 ^ 64 := toNatBits_lt64 x
  have hE : tE X ≤ 962 := by unfold tE; omega
  obtain ⟨hr, hQ, hF, hFQ⟩ := tiny_round hE
  have e : tinyWord X = (if X / 2 ^ 63 = 1 then 2 ^ 63 else 0) + (tEE X - 1 + tK X) * 2 ^ 52 +
      (tR X + 2 ^ tK X) / 2 ^ (tK X + 1) := by
    unfold tinyWord; split_ifs with h <;> [rw [h]; rw [show X / 2 ^ 63 = 0 by omega]] <;> ring
  obtain ⟨hf, hv⟩ := val_ofNatBits_grid (decide (X / 2 ^ 63 = 1)) _ _ hQ hF hFQ
  simp only [decide_eq_true_eq] at hf hv
  rw [e]
  refine ⟨hf, ?_⟩
  rw [hv, hr, mul_assoc]

/-- The dyadic is within `2^-126·π|x|` of `π|x|`. -/
theorem tiny_near (X : ℕ) :
    |((2 * (tM X * piC) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202) -
        Real.pi * ((tM X : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1075))| ≤
      Real.pi * ((tM X : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1075)) / 2 ^ 126 ∨ tM X = 0 := by
  rcases Nat.eq_zero_or_pos (tM X) with h | h
  · exact Or.inr h
  left
  obtain ⟨hC1, hC2⟩ := piC_bounds
  have hm : (1 : ℝ) ≤ ((tM X : ℕ) : ℝ) := by
    have : 1 ≤ tM X := h
    exact_mod_cast this
  set m : ℝ := ((tM X : ℕ) : ℝ)
  set g : ℝ := (2 : ℝ) ^ ((tEE X : ℤ) - 1202) with hg
  have hg0 : 0 < g := by positivity
  have e1 : (2 : ℝ) ^ ((tEE X : ℤ) - 1075) = g * 2 ^ 127 := by
    rw [hg, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rw [e1]
  push_cast
  rw [show (2 * (m * piC) + 1) * g - Real.pi * (m * (g * 2 ^ 127)) =
      g * (1 - 2 * m * (Real.pi * 2 ^ 126 - piC)) by ring, abs_mul, abs_of_pos hg0]
  have hpi := Real.pi_gt_three
  have hb : |1 - 2 * m * (Real.pi * 2 ^ 126 - piC)| ≤ 2 * m := by
    rw [abs_le]; constructor <;> nlinarith
  calc g * |1 - 2 * m * (Real.pi * 2 ^ 126 - piC)| ≤ g * (2 * m) := mul_le_mul_of_nonneg_left hb hg0.le
    _ ≤ Real.pi * (m * (g * 2 ^ 127)) / 2 ^ 126 := by
      rw [show Real.pi * (m * (g * 2 ^ 127)) / 2 ^ 126 = 2 * Real.pi * m * g by ring]
      have : 0 ≤ 2 * m * g := by positivity
      nlinarith [mul_nonneg (sub_nonneg.2 (le_of_lt (by linarith : (1 : ℝ) < Real.pi))) this]

/-- **The word `tinyWord` is `RN(πx)`** below `2^-60`, off zero (axiom `Mathri.TMD.pix_tmd`). -/
theorem tinyWord_pix {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60)
    (h0 : val x ≠ 0) :
    Fin64 (ExecFloat.Binary.ofNatBits (tinyWord (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (tinyWord (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.pi * val x) := by
  obtain ⟨hf, hv⟩ := tinyWord_val ht
  refine ⟨hf, ?_⟩
  rw [hv]
  set X := ExecFloat.Binary.toNatBits x
  have hd := val_tM hx
  have hm0 : tM X ≠ 0 := by
    intro h; apply h0; rw [hd, h]; simp
  have hn := (tiny_near X).resolve_right hm0
  set a : ℝ := (tM X : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1075) with ha
  have hapos : 0 < a := by
    have : (0 : ℝ) < tM X := by exact_mod_cast Nat.pos_of_ne_zero hm0
    positivity
  set sg : ℝ := if X / 2 ^ 63 = 1 then -1 else 1 with hsg
  have hxa : val x = sg * a := by rw [hd, ha]; ring
  -- a binary64 of value `a`
  obtain ⟨y, hy, hya⟩ : ∃ y : Binary64, Fin64 y ∧ val y = a := by
    by_cases h : X / 2 ^ 63 = 1
    · refine ⟨-x, neg_fin hx, ?_⟩
      rw [val_neg hx, hxa, hsg, if_pos h]; ring
    · refine ⟨x, hx, ?_⟩
      rw [hxa, hsg, if_neg h]; ring
  have hal : a < 1 / 2 ^ 60 := by
    have : |val x| = a := by
      rw [hxa, abs_mul, abs_of_pos hapos, hsg]; split_ifs <;> simp
    rw [← this]; exact hs
  have htmd := Mathri.TMD.pix_tmd y hy (by rw [hya]; exact hapos) (by rw [hya]; exact hal)
  rw [hya] at htmd
  have hr := round_eq_of_tmd64 (by positivity) htmd (hn.trans (by
    have : 0 ≤ Real.pi * a := by positivity
    exact div_le_div_of_nonneg_left this (by positivity) (by norm_num)))
  rw [hr, hxa, hsg]
  split_ifs
  · rw [show Real.pi * (-1 * a) = -(Real.pi * a) by ring, Model.roundAt_neg_nearest]; ring
  · rw [one_mul, one_mul]

end Mathri.Pi
