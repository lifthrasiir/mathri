/-
The last rounding of a binary64, of either sign, whose result is a normal binary32, on its word and so to
nearest in every rounding mode: the ordinary branch of `Mathri.F32.rndWIR` with the exponent adjustment folded
into the rounding bias, as `Mathri.F32.rndNormalIR`, which is for a positive one.
-/
module

public import Mathri.F32.RndW
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- The word program: the sign bit goes past the 32 bits kept of the sum, and is put back. -/
def rndMidB (b : BitVec 64) : BitVec 32 :=
  ((b + 0xc80000000fffffff#64 + ((b >>> 29) &&& 1#64)) >>> 29).setWidth 32 |||
    ((b >>> 32).setWidth 32 &&& 0x80000000#32)

/-- A binary64 rounded to a normal binary32 on its word. -/
def rndMidF (y : Binary64) : Binary32 :=
  ExecFloat.Binary.ofNatBits (rndMidB (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).toNat

/-- The MathriIR of `rndMidF`. -/
def rndMidIR {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .f32 :=
  .let_ "U" (.note (.rem "Round to float on the bits (nearest, ties to even), in any rounding mode: a normal result.")
    (.bits64 y)) <|
  .ofBits (.or
    (.trunc (.shr (.iadd (.iadd (v# 0) (.word 0xc80000000fffffff#64)) (.and (.shr (v# 0) 29) (.word 1#64))) 29))
    (.and (.trunc (.shr (v# 0) 32)) (.word 0x80000000#32)))

theorem rndMidIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (rndMidIR a).evalM m pool ρ = rndMidF (a.evalM m pool ρ) := rfl

private theorem word_eq (b : BitVec 64) (h1 : 897 * 2 ^ 52 ≤ b.toNat % 2 ^ 63)
    (h2 : b.toNat % 2 ^ 63 < 1150 * 2 ^ 52) : rndMidB b = rndWB b := by
  have hb := b.isLt
  have hA : (b &&& 0x7fffffffffffffff#64).toNat = b.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have he : ¬((b &&& 0x7fffffffffffffff#64) >>> 52).toNat < (897#64).toNat := by
    rw [BitVec.toNat_ushiftRight, hA, Nat.shiftRight_eq_div_pow, show (897#64).toNat = 897 from rfl]
    omega
  have one (c : BitVec 64) : ((c >>> 29) &&& 1#64).toNat = c.toNat / 2 ^ 29 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have sg : ((b >>> 32).setWidth 32 &&& 0x80000000#32).toNat = b.toNat / 2 ^ 63 * 2 ^ 31 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : b.toNat / 2 ^ 63 = 1
    · rw [h, show decide (b.toNat / 2 ^ 32 % 2 ^ 32 / 2 ^ 31 % 2 = 1) = true from decide_eq_true (by omega)]
      rfl
    · rw [show b.toNat / 2 ^ 63 = 0 by omega,
        show decide (b.toNat / 2 ^ 32 % 2 ^ 32 / 2 ^ 31 % 2 = 1) = false from decide_eq_false (by omega)]
      rfl
  have lo : (((b + 0xc80000000fffffff#64 + ((b >>> 29) &&& 1#64)) >>> 29).setWidth 32).toNat =
      (b.toNat % 2 ^ 63 + (2 ^ 28 - 1) + b.toNat / 2 ^ 29 % 2 - 896 * 2 ^ 52) / 2 ^ 29 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      BitVec.toNat_add, one, show (0xc80000000fffffff#64).toNat = 0xc80000000fffffff from rfl]
    have : b.toNat / 2 ^ 29 % 2 ≤ 1 := by omega
    generalize b.toNat / 2 ^ 29 % 2 = q at *
    clear he hA one sg
    omega
  have hlt : (b.toNat % 2 ^ 63 + (2 ^ 28 - 1) + b.toNat / 2 ^ 29 % 2 - 896 * 2 ^ 52) / 2 ^ 29 < 2 ^ 31 := by
    have : b.toNat / 2 ^ 29 % 2 ≤ 1 := by omega
    generalize b.toNat / 2 ^ 29 % 2 = q at *
    clear he hA one sg lo
    omega
  apply BitVec.eq_of_toNat_eq
  unfold rndMidB rndWB
  simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
  have par : (b &&& 0x7fffffffffffffff#64).toNat / 2 ^ 29 % 2 = b.toNat / 2 ^ 29 % 2 := by rw [hA]; omega
  rw [BitVec.toNat_or, lo, sg, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, one, par, hA, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (0xfffffff#64).toNat = 2 ^ 28 - 1 from rfl,
    show (0x3800000000000000#64).toNat = 896 * 2 ^ 52 from rfl, mul_comm (b.toNat / 2 ^ 63) (2 ^ 31),
    Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt hlt]
  have : b.toNat / 2 ^ 29 % 2 ≤ 1 := by omega
  generalize b.toNat / 2 ^ 29 % 2 = q at *
  clear he hA one sg lo hlt par
  omega

/-- On a binary64 from `2^-126` to below `2^127` in magnitude it is the general word rounding. -/
theorem rndMidF_eq {y : Binary64} (hy : F64.Fin64 y) (hl : 1 / 2 ^ 126 ≤ |F64.val y|)
    (hh : |F64.val y| < 2 ^ 127) : rndMidF y = rndWF y := by
  have h64 := F64.toNatBits_lt64 y
  have h1 : 897 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    refine le_of_not_gt fun he => ?_
    have h' := (F64.word_cmp hy (c := 897 * 2 ^ 52) (by norm_num)).1 he
    rw [show F64.wordAbs (897 * 2 ^ 52) = 1 / 2 ^ 126 by unfold F64.wordAbs; norm_num] at h'
    exact (not_lt.2 hl) h'
  have h2 : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1150 * 2 ^ 52 := by
    refine lt_of_not_ge fun he => ?_
    obtain ⟨-, c2, c3⟩ := F64.word_cmp hy (c := 1150 * 2 ^ 52) (by norm_num)
    rw [show F64.wordAbs (1150 * 2 ^ 52) = 2 ^ 127 by unfold F64.wordAbs; norm_num] at c2 c3
    rcases Nat.lt_or_eq_of_le he with h | h
    · exact lt_asymm hh (c3 h)
    · exact hh.ne (c2 h.symm)
  exact congrArg (fun w : BitVec 32 => (ExecFloat.Binary.ofNatBits w.toNat : Binary32))
    (word_eq _ (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]) (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]))

end Mathri.F32
