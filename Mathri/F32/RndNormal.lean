/-
Last rounding of a positive, normal-sized binary64 kernel result to binary32.
Folding the exponent adjustment into the rounding bias leaves a single shift.
-/
module

public import Mathri.F32.RndB
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- The ordinary branch of `rndWIR` when the sign is clear and no subnormal
output can arise. The low bit of the retained field breaks ties to even. -/
def rndNormalIR {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .f32 :=
  .let_ "U" (.bits64 y) <|
  .ofBits (.trunc (.shr (.iadd (.iadd (v# 0) (.word 0xc80000000fffffff#64))
    (.and (.shr (v# 0) 29) (.word 1#64))) 29))

private theorem normal_word (b : BitVec 64) (h : 897 * 2 ^ 52 ≤ b.toNat) (hs : b.toNat < 2 ^ 63) :
    ((b + 0xc80000000fffffff#64 + ((b >>> 29) &&& 1#64)) >>> 29).setWidth 32 = rndWB b := by
  have ha : b &&& 0x7fffffffffffffff#64 = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs]
  have he : ¬(b >>> 52).toNat < (897#64).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (897#64).toNat = 897 from rfl]
    omega
  have hz : b >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hs]
    rfl
  simp only [rndWB, ha, he, decide_false, Bool.false_eq_true, ↓reduceIte, hz, BitVec.zero_shiftLeft,
    BitVec.add_zero]
  rw [show 0xc80000000fffffff#64 = 0xfffffff#64 - 0x3800000000000000#64 from rfl]
  have eq (k : BitVec 64) :
      b + (0xfffffff#64 - 0x3800000000000000#64) + k =
      b + 0xfffffff#64 + k - 0x3800000000000000#64 := by
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  rw [eq]

/-- Rounding used by `rndNormalIR`. -/
def rndNormalF (y : Binary64) : Binary32 :=
  let b := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)
  ExecFloat.Binary.ofNatBits
    (((b + 0xc80000000fffffff#64 + ((b >>> 29) &&& 1#64)) >>> 29).setWidth 32).toNat

theorem rndNormalIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (a : Exp Γ .f64) (ρ : Env Γ) :
    (rndNormalIR a).evalM m pool ρ = rndNormalF (a.evalM m pool ρ) := rfl

/-- The word path gives the same result as the general word conversion at
a positive binary32 normal magnitude. -/
theorem rndNormalF_eq {y : Binary64} (hy : F64.Fin64 y) (hl : 1 / 2 ^ 126 ≤ F64.val y) :
    rndNormalF y = rndWF y := by
  have hp : 0 < F64.val y := lt_of_lt_of_le (by norm_num) hl
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    exact lt_of_not_ge fun h => (not_le.2 hp) ((F64.val_word_sign y hy).2.1 h)
  have h : 897 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y := by
    refine le_of_not_gt fun he => ?_
    have h' := (F64.word_cmp hy (c := 897 * 2 ^ 52) (by norm_num)).1 (by rwa [Nat.mod_eq_of_lt hs])
    rw [abs_of_pos hp, show F64.wordAbs (897 * 2 ^ 52) = 1 / 2 ^ 126 by unfold F64.wordAbs; norm_num] at h'
    exact (not_lt.2 hl) h'
  have e := normal_word (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
    (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  exact congrArg (fun w : BitVec 32 => (ExecFloat.Binary.ofNatBits w.toNat : Binary32)) e

end Mathri.F32
