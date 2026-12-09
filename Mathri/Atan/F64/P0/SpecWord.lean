/-
Words of the binary64 `atan_p0`, `asin_p0` and `acos_p0` (`Mathri.Atan.atan64F`, …): the word
`absW x` of `|x|` and its value, the sign step `a64Sgn`, the thresholds the branches compare
`|x|`'s word with, NaNs and zeros, and the constants `π/2` and `π` as double-doubles.
-/
import Mathri.Atan.F64.P0.Kernel
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.PiBounds

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words and the sign -/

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

/-! ## `|x|` -/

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

/-! ## Comparisons -/

theorem sp64_lt {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a < c) : wordAbs a < wordAbs c := wordAbs_lt ha h

theorem sp64_le {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a ≤ c) : wordAbs a ≤ wordAbs c := by
  rcases h.lt_or_eq with h | rfl
  · exact (wordAbs_lt ha h).le
  · exact le_rfl

theorem sp64_wa_huge : wordAbs 0x4350000000000000 = 2 ^ 54 := by unfold wordAbs; norm_num
theorem sp64_wa_at : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
theorem sp64_wa_as : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
theorem sp64_wa_ac : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num
theorem sp64_wa_one : wordAbs wOne64 = 1 := by unfold wordAbs wOne64; norm_num
theorem sp64_wa_one1 : wordAbs (wOne64 + 1) = 1 + 1 / 2 ^ 52 := by unfold wordAbs wOne64; norm_num
/-- `A1`, the value of `wISq2` (`RN(1/√2)`), and `A0`, the binary64 below it. -/
theorem sp64_wa_isq : wordAbs wISq2 = 6369051672525773 / 2 ^ 53 := by unfold wordAbs wISq2; norm_num
theorem sp64_wa_isq1 : wordAbs (wISq2 - 1) = 1592262918131443 / 2 ^ 51 := by
  unfold wordAbs wISq2; norm_num

/-- A finite word is below that of `∞`. -/
theorem sp64_fin_lt {x : Binary64} (hx : Fin64 x) : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
  have := (fin_iff_word64 x).1 hx
  have := toNatBits_lt64 x
  omega

/-- A word below `1`'s plus one is a finite value in `[-1, 1]`. -/
theorem sp64_dom {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1) :
    Fin64 x ∧ |val x| ≤ 1 := by
  have hx : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; unfold wOne64 at h; have := toNatBits_lt64 x; omega
  refine ⟨hx, ?_⟩
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := wOne64) (by unfold wOne64; norm_num)
  rw [sp64_wa_one] at h1 h2
  rcases (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 ∨
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 by omega) with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

/-- A zero has the word `0` or `2^63`. -/
theorem sp64_zero {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
  by_contra h; exact (val_word_sign x hx).2.2.1 h h0

set_option maxRecDepth 8000 in
/-- Below `2^52` the word is subnormal or zero, below `2^-1022`. -/
theorem sp64_sub {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| ≤ 1 / 2 ^ 55 := by
  have := abs_val_lt_of_word h
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 55 := by
    rw [show (1 : ℝ) / 2 ^ 55 = 2 ^ (-55 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact (this.trans_le h2).le

/-- `|x|` below the value of a normal word `c`, from the words. -/
theorem sp64_abs_lt {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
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
theorem sp64_inf_word {x : Binary64} (hx : ¬ Fin64 x) :
    2047 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hx ((fin_iff_word64 x).2 h)
  have hw := toNatBits_lt64 x
  omega

/-! ## Constants -/

theorem sp64_zero64 : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sp64_PI2h : Fin64 (d64 wPI2h) ∧ val (d64 wPI2h) = 884279719003555 / 2 ^ 49 := by
  have := of_decodes (w := wPI2h) (q := 884279719003555 / 2 ^ 49) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sp64_PI2l : Fin64 (d64 wPI2l) ∧ val (d64 wPI2l) = 4967757600021511 / 2 ^ 106 := by
  have := of_decodes (w := wPI2l) (q := 4967757600021511 / 2 ^ 106) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sp64_PIh : Fin64 (d64 wPIh) ∧ val (d64 wPIh) = 884279719003555 / 2 ^ 48 := by
  have := of_decodes (w := wPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sp64_PIl : Fin64 (d64 wPIl) ∧ val (d64 wPIl) = 4967757600021511 / 2 ^ 105 := by
  have := of_decodes (w := wPIl) (q := 4967757600021511 / 2 ^ 105) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- `PI2h + PI2l` is `π/2` to `2^-90`, `PI2h` alone to `2^-53`. -/
theorem sp64_pi2 :
    |val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2| ≤ 1 / 2 ^ 90 ∧
      |val (d64 wPI2h) - Real.pi / 2| ≤ 1 / 2 ^ 53 := by
  rw [sp64_PI2h.2, sp64_PI2l.2]
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2]

/-- `PIh + PIl` is `π` to `2^-90`, `PIh` alone to `2^-52`. -/
theorem sp64_pi :
    |val (d64 wPIh) + val (d64 wPIl) - Real.pi| ≤ 1 / 2 ^ 90 ∧
      |val (d64 wPIh) - Real.pi| ≤ 1 / 2 ^ 52 := by
  rw [sp64_PIh.2, sp64_PIl.2]
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2]

/-- `|x|` below a word: below its value, or `2^-55` for a subnormal word. -/
theorem sp64_abs_le_of {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ max (wordAbs c) (1 / 2 ^ 55) := by
  by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
  · exact (sp64_sub h0).trans (le_max_right _ _)
  · exact (sp64_abs_lt hx hc h).le.trans (le_max_left _ _)

/-! The words of `±∞` and of `-RN(π/2)`. -/

theorem sp64_inf_val : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
    0x7ff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)

theorem sp64_ninf_val : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64) =
    0xfff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)

theorem sp64_neg_PI2h : -(d64 wPI2h) = ExecFloat.Binary.ofNatBits 0xbff921fb54442d18 := by
  rw [← sp64_xor_neg, toNatBits_ofNatBits_lt _ (by unfold wPI2h; norm_num)]
  rfl

end Mathri.Atan
