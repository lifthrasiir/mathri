/-
The binary32 word of a value and what programs read off it: the word without its sign bit, the
sign step `sgnOr` (negate when a sign bit is set), the quiet NaN, and the finiteness and NaN tests
on `|x|`'s word.
-/
module

public import Mathri.F32.Bits
public import Mathri.F32.Cmp
public import Mathri.F32.Class
public import Mathri.F32.Sign
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The quiet NaN of binary32. -/
def nan32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7fc00000

/-- The binary64 value of the binary32 of word `w`. -/
def ofW (w : BitVec 32) : Binary64 := F64.extF (ExecFloat.Binary.ofNatBits w.toNat)

/-- `r`, negated when `ux` has its sign bit set. -/
def sgnOr (r : Binary32) (ux : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits r) ^^^ (ux &&& 0x80000000#32)).toNat)

/-- The word of `x`. -/
abbrev wordOf (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

theorem word_abs_toNat (w : ℕ) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w &&& 0x7fffffff#32).toNat = w % 2 ^ 31 := by
  have c : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
  rw [BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw]

theorem wordOf_toNat (x : Binary32) : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt x)]

theorem ax_toNat (x : Binary32) :
    (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  word_abs_toNat _ (bits32_lt x)

/-- The word of `|x|`. -/
theorem toNatBits_abs (x : Binary32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = (wordOf x &&& 0x7fffffff#32).toNat := by
  rw [toNatBits_abs32, ax_toNat]

theorem sign_mask32 (w : ℕ) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w &&& 0x80000000#32) = if w < 2 ^ 31 then 0#32 else 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow]
  split_ifs with h
  · have : w.testBit 31 = false := Nat.testBit_lt_two_pow h
    simp [this]
  · have : w.testBit 31 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [this]

/-- The sign step: `r` for a clear sign bit, `-r` otherwise. -/
theorem sgnOr_eq (x r : Binary32) :
    sgnOr r (wordOf x) = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then r else -r := by
  unfold sgnOr
  rw [sign_mask32 _ (bits32_lt x)]
  split_ifs
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt r),
      ExecFloat.Binary.ofNatBits_toNatBits]
  · exact ofNatBits_xor_sign r

/-- A finite `x` passes the finiteness test. -/
theorem fin_ax {x : Binary32} (hx : Fin32 x) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
  have hfw := (fin_iff_word x).1 hx
  have := bits32_lt x
  rw [ax_toNat, show (0x7f800000#32).toNat = 255 * 2 ^ 23 from rfl]; omega

/-- A NaN's word without the sign bit is above that of `∞`. -/
theorem nan_ax {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat := by
  have hnf := nan_not_fin hx
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hnf ((fin_iff_word x).2 h)
  rw [ax_toNat, show (0x7f800001#32).toNat = 255 * 2 ^ 23 + 1 from rfl]
  intro hlt
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 255 * 2 ^ 23 := by have := bits32_lt x; omega
  -- then `x` is an infinity
  have hinf : x = ExecFloat.Binary.ofNatBits 0x7f800000 ∨ x = ExecFloat.Binary.ofNatBits 0xff800000 := by
    have := bits32_lt x
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
        ExecFloat.Binary.toNatBits x = 0xff800000) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  rcases hinf with h | h <;> rw [h] at hx <;> exact absurd hx (by decide)

theorem nan32_isNaN : ExecFloat.Binary.isNaN nan32 = true := by decide

theorem word32_toNat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

/-- Setting the sign bit of a word below `2^31` adds `2^31`. -/
theorem toNat_xor_sign {w : ℕ} (hw : w < 2 ^ 31) :
    (BitVec.ofNat 32 w ^^^ 0x80000000#32).toNat = w + 2 ^ 31 := by
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change w ^^^ 2 ^ 31 = w + 2 ^ 31
  have hor : 2 ^ 31 * 1 + w = 2 ^ 31 * 1 ||| w := Nat.two_pow_add_eq_or_of_lt hw 1
  rw [show w + 2 ^ 31 = 2 ^ 31 * 1 + w by ring, hor]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_or, mul_one, Nat.testBit_two_pow]
  by_cases h : i = 31
  · subst h; simp [Nat.testBit_lt_two_pow hw]
  · simp [Ne.symm h]

end Mathri.F32
