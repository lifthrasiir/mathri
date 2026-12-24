/-
What a program reads off the word of a binary64 `x` instead of comparing doubles (MathriIR has no
binary64 comparison): finiteness, the binades of `|x|` and the sign.
-/
module

import Mathri.F64.Bits
public import Mathri.F64.EFT
public import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The binary64 value of a word. -/
abbrev ofW64 (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

/-- The word of a binary64 value. -/
abbrev word64 (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The word of `-1021`. -/
def wM1021 : Nat := 0xc08fe80000000000

/-- The word of a result left undecided (`paUnd` of the accurate paths). -/
def wUnd : BitVec 64 := 0xffffffffffffffff#64

set_option maxRecDepth 10000 in
/-- Below the binade `T` of the exponent field: `|x| < 2^(T-1023)`. -/
theorem abs_lt_of_word {x : Binary64} (hx : Fin64 x) {T : ℕ} (hT : 1 ≤ T)
    (h : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 < T) : |val x| < 2 ^ ((T : ℤ) - 1023) := by
  by_cases h0 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0
  · have hE := (fields_of_word (ExecFloat.Binary.toModel x)).2.1
    have h' := model_abs_toReal_lt_of_expField_eq_zero _ (by rw [hE]; exact h0)
    have h'' : |val x| < 2 ^ (-1022 : ℤ) := h'
    exact h''.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  rw [val_of_word x hx h0, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul]
  have hm : ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    have : ExecFloat.Binary.toNatBits x % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    exact_mod_cast (by omega : 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 < 2 ^ 53)
  generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at h h0 ⊢
  calc ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075)
      < 2 ^ 53 * 2 ^ ((E : ℤ) - 1075) := mul_lt_mul_of_pos_right hm (two_zpow_pos _)
    _ = 2 ^ ((E : ℤ) - 1022) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    _ ≤ 2 ^ ((T : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)

set_option maxRecDepth 10000 in
/-- At or above the binade `T ≥ 1`: `2^(T-1023) ≤ |x|`, and the word reads off the sign. -/
theorem le_abs_of_word {x : Binary64} (hx : Fin64 x) {T : ℕ} (hT : 1 ≤ T)
    (h : T ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048) :
    2 ^ ((T : ℤ) - 1023) ≤ |val x| ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 ≤ val x) ∧
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → val x ≤ 0) := by
  have h0 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0 := by omega
  have hv := val_of_word x hx h0
  have hw := toNatBits_lt64 x
  have hp : (0 : ℝ) ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) *
      2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by positivity
  refine ⟨?_, fun hs => ?_, fun hs => ?_⟩
  · rw [hv, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
    have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    rw [hs, one_mul]
    have hm : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) := by
      push_cast; have : (0 : ℝ) ≤ (ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) := Nat.cast_nonneg _
      linarith
    generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at h h0 ⊢
    calc (2 : ℝ) ^ ((T : ℤ) - 1023) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 52 * 2 ^ ((E : ℤ) - 1075) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (two_zpow_pos _).le
  · have : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
    simp only [hv, this, ite_false, one_mul]; exact hp
  · have : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
    simp only [hv, this, ite_true]; linarith

/-- `ulp` does not see the sign. -/
theorem ulp_neg (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))

/-! ## Words of the programs

`|x|`'s word, the sign step `a64Sgn` (`r` with the sign of `x` put in), and what they read off the
words: values, comparisons, NaNs, infinities and zeros. -/

/-- `0`. -/
def wZero64 : Nat := 0

/-- The quiet NaN returned off the domain. -/
def wNaN64 : Nat := 0x7ff8000000000000

/-- The sign bit. -/
def wSgn64 : BitVec 64 := 0x8000000000000000#64

/-- `|x|`'s word. -/
abbrev absW (x : Binary64) : BitVec 64 := bits64 x &&& 0x7fffffffffffffff#64

/-- `r` with the sign of `x` flipped in: `r`'s word XOR `x`'s sign bit. -/
def a64Sgn (r x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (bits64 r ^^^ (bits64 x &&& wSgn64)).toNat

set_option exponentiation.threshold 2000

theorem sp64_bits (x : Binary64) : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

theorem sp64_absW (x : Binary64) : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]

/-- Flipping bit 63 of a word is IEEE negation. -/
theorem sp64_xor_neg (y : Binary64) :
    (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ 0x8000000000000000#64).toNat) : Binary64) =
      -y := by
  apply Configured.Family.toModel_injective
  change Model.ofNatBits _ = ExecFloat.Binary.toModel (-y)
  rw [ExecFloat.Binary.toModel_neg]
  have hb : ExecFloat.Binary.toNatBits y = (ExecFloat.Binary.toModel y).bits.toNat := rfl
  rw [hb]
  generalize ExecFloat.Binary.toModel y = m
  simp only [Model.neg, Model.toggleSign, Model.ofNatBits]
  congr 1
  obtain ⟨b⟩ := m
  have key : ∀ c : BitVec 64, BitVec.ofNat 64
      (BitVec.ofNat 64 (BitVec.ofNat 64 c.toNat ^^^ 0x8000000000000000#64).toNat).toNat =
      c ^^^ BitVec.ofNat 64 (2 ^ 63) := by
    intro c; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  exact key b

theorem sp64_sign_mask (w : ℕ) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w &&& 0x8000000000000000#64) =
      if w < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow]
  split_ifs with h
  · have : w.testBit 63 = false := Nat.testBit_lt_two_pow h
    simp [this]
  · have : w.testBit 63 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [this]

/-- The sign step: `r` for a clear sign bit of `x`, `-r` otherwise. -/
theorem sp64_sgn (r x : Binary64) :
    a64Sgn r x = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then r else -r := by
  unfold a64Sgn wSgn64
  rw [sp64_sign_mask _ (toNatBits_lt64 x)]
  split_ifs
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 r),
      ExecFloat.Binary.ofNatBits_toNatBits]
  · exact sp64_xor_neg r

set_option maxRecDepth 8000 in
/-- The word of `|x|`, for a normal `x`: finite, of value `|x|`. -/
theorem sp64_abs {x : Binary64} (hx : Fin64 x) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (d64 (absW x).toNat) ∧
      ExecFloat.Binary.toNatBits (d64 (absW x).toNat) = ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      val (d64 (absW x).toNat) = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) ∧
      |val x| = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  rw [sp64_absW]
  have hw := toNatBits_lt64 x
  have hfx := (fin_iff_word64 x).1 hx
  have ht : ExecFloat.Binary.toNatBits (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := toNatBits_ofNatBits_lt _ (by omega)
  have hf : Fin64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
    show ExecFloat.Binary.isFinite _ = true
    rw [fin_iff_word64, ht]; omega
  refine ⟨hf, ht, ?_, ?_⟩
  · rw [val_word hf (by rw [ht]; omega), ht, Nat.mod_mod_of_dvd _ (by norm_num)]
    simp only [show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 by omega, ite_true, one_mul]
  · rw [val_word hx hn, abs_mul, abs_of_pos (wordAbs_pos _)]
    split_ifs <;> simp

/-- The value of `x` from that of `|x|` and its sign bit. -/
theorem sp64_val_sign {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := val_word hx hn

/-- **The odd shell**: the sign of `x` put on a result within an ulp of `g(|x|)`. -/
theorem sp64_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (hr : Fin64 r)
    (h : |val r - g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63))| ≤
      ulp (g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) :
    Fin64 (a64Sgn r x) ∧ |val (a64Sgn r x) - g (val x)| ≤ 2 ^ (0 : ℤ) * ulp (g (val x)) := by
  rw [sp64_sgn, sp64_val_sign hx hn, zpow_zero, one_mul]
  split_ifs
  · simpa using ⟨hr, h⟩
  · refine ⟨neg_fin hr, ?_⟩
    rw [val_neg hr, neg_one_mul, hodd, ulp_neg, show -val r - -g _ = -(val r - g _) by ring, abs_neg]
    exact h

theorem sp64_lt {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a < c) : wordAbs a < wordAbs c := wordAbs_lt ha h

theorem sp64_le {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a ≤ c) : wordAbs a ≤ wordAbs c := by
  rcases h.lt_or_eq with h | rfl
  · exact (wordAbs_lt ha h).le
  · exact le_rfl

theorem sp64_wa_one : wordAbs wOne64 = 1 := by unfold wordAbs wOne64; norm_num

theorem sp64_wa_one1 : wordAbs (wOne64 + 1) = 1 + 1 / 2 ^ 52 := by unfold wordAbs wOne64; norm_num

/-- A finite word is below that of `∞`. -/
theorem sp64_fin_lt {x : Binary64} (hx : Fin64 x) : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
  have := (fin_iff_word64 x).1 hx
  have := toNatBits_lt64 x
  omega

/-- A zero has the word `0` or `2^63`. -/
theorem sp64_zero {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
  by_contra h; exact (val_word_sign x hx).2.2.1 h h0

set_option maxRecDepth 8000 in
/-- Below `2^52` the word is subnormal or zero, below `2^-1022`. -/
private theorem sp64_sub {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| ≤ 1 / 2 ^ 55 := by
  have := abs_val_lt_of_word h
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 55 := by
    rw [show (1 : ℝ) / 2 ^ 55 = 2 ^ (-55 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact (this.trans_le h2).le

/-- `|x|` below the value of a normal word `c`, from the words. -/
private theorem sp64_abs_lt {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| < wordAbs c :=
  (word_cmp hx hc).1 h

theorem sp64_isNaN_nan : ExecFloat.Binary.isNaN (d64 wNaN64) = true := by decide

theorem sp64_nan_not_fin {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := by
  intro hf
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
  exact Bool.false_ne_true (this.symm.trans hf)

/-- A NaN's word without the sign bit is above that of `∞`. -/
theorem sp64_nan_word {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7ff0000000000001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have hnf := sp64_nan_not_fin hx
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hnf ((fin_iff_word64 x).2 h)
  have hw := toNatBits_lt64 x
  by_contra hlt
  have hinf : x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∨
      x = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  rcases hinf with h | h <;> rw [h] at hx <;> exact absurd hx (by decide)

/-- A non-finite word is at least that of `∞`. -/
private theorem sp64_inf_word {x : Binary64} (hx : ¬ Fin64 x) :
    2047 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hx ((fin_iff_word64 x).2 h)
  have hw := toNatBits_lt64 x
  omega

theorem sp64_zero64 : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- `|x|` below a word: below its value, or `2^-55` for a subnormal word. -/
theorem sp64_abs_le_of {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ max (wordAbs c) (1 / 2 ^ 55) := by
  by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
  · exact (sp64_sub h0).trans (le_max_right _ _)
  · exact (sp64_abs_lt hx hc h).le.trans (le_max_left _ _)

theorem sp64_inf_val : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
    0x7ff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)

theorem sp64_ninf_val : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64) =
    0xfff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)

theorem m1022_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 56 := by
  rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- Every `ulp` is at least the subnormal spacing. -/
theorem ulp64_ge_min (v : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
  obtain ⟨c, hc, hu, -⟩ := ulp_spec v
  rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc

/-- `¬ a < c` reads as `wordAbs c ≤ |x|`. -/
theorem word_ge {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : wordAbs c ≤ |val x| := by
  obtain ⟨-, h2, h3⟩ := word_cmp hx hc
  rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
  · exact (h3 h').le
  · exact (h2 h'.symm).ge

theorem word64_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)

theorem word64_abs_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]

set_option maxRecDepth 100000 in
/-- From `2^-56` up, the word of `x` has a nonzero exponent field. -/
theorem word_normal {x : Binary64} (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra h
  have := abs_val_lt_of_word (x := x) (by omega)
  exact lt_irrefl _ (htiny.trans_lt (this.trans_le m1022_le))

/-- `ux < c` bounds `|x|` by the binary64 just below `c`. -/
private theorem abs_le_of_word_lt {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 < c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ wordAbs (c - 1) := by
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := c - 1) (by omega)
  rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ c - 1 by omega) with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

end Mathri.F64
