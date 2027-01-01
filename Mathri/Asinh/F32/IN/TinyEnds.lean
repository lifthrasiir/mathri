/-
The ends of the tiny inputs of the binary32 interval versions (`Mathri.F32.tinyBelowF`, `tinyAboveF`) by
arithmetic on the words, without a choice: the sign of `x` is not to be predicted, and a vector has both.
With `ux` the word of `x` and `ax` that of `|x|`,

    d = ax + (2^31 - 1)                      bit 31 set for x ≠ 0
    n = (d & ux) >> 31,  p = (d >> 31) - n   1 for x < 0, and 1 for x > 0
    [x⁻, x] for x > 0, [x, x⁺] for x < 0:   lo = ux - p,  hi = ux - n      (tinyBelow2IR)
    [x, x⁺] for x > 0, [x⁻, x] for x < 0:   lo = ux + n,  hi = ux + p      (tinyAbove1IR, for x ≠ 0 alone:
                                                                            n is the sign bit, p = 1 - n)
-/
module

public import Mathri.F32.InShell
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The ends `lo` and `hi` on `[p, n, d, ax, ux, x]`. -/
def tinyEndsIR (lo hi : Exp [.u32, .u32, .u32, .u32, .u32, .f32] .u32) :
    Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  -- d: [ax, ux, x], n: [d, ax, ux, x], p: [n, d, ax, ux, x]
  .note (.rem "the ends are x and a neighbour: d >> 31 is 1 but for x = 0; n = 1 for x < 0, p = 1") <|
  .note (.rem "for x > 0") <|
  .let_ "d" (.iadd (v# 0) (.word 0x7fffffff#32)) (.let_ "n" (.shr (.and (v# 0) (v# 2)) 31)
    (.let_ "p" (.isub (.shr (v# 1) 31) (v# 0)) (.tcons (.ofBits lo) (.tcons (.ofBits hi) .tnil))))

def tinyBelow2IR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  tinyEndsIR (.isub (v# 4) (v# 0)) (.isub (v# 4) (v# 1))

/-- `tinyAboveF` for `x ≠ 0`. -/
def tinyAbove1IR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  -- n: [ax, ux, x]
  .note (.rem "the ends are x and its neighbour away from zero; n = 1 for x < 0") <|
  .let_ "n" (.shr (v# 1) 31) (.tcons (.ofBits (.iadd (v# 2) (v# 0)))
    (.tcons (.ofBits (.iadd (v# 2) (.isub (.word 1#32) (v# 0)))) .tnil))

/-- `d >> 31`. -/
private theorem nz_eq (ux : BitVec 32) : ((ux &&& 0x7fffffff#32) + 0x7fffffff#32) >>> 31 =
    if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then 0#32 else 1#32 := by
  have h2 : (ux &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
    rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by norm_num)
  generalize ux &&& 0x7fffffff#32 = a at h2 ⊢
  have e : ((a + 0x7fffffff#32) >>> 31).toNat = (a.toNat + 2147483647) / 2147483648 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      show (0x7fffffff#32).toNat = 2147483647 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [show (1#32).toNat = 1 from rfl]
  split_ifs with h
  · apply BitVec.eq_of_toNat_eq
    rw [e, show (0#32).toNat = 0 from rfl]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [e, show (1#32).toNat = 1 from rfl]; omega

/-- `s`. -/
private theorem s_eq (ux : BitVec 32) :
    ux >>> 31 = if ux.toNat < (0x80000000#32).toNat then 0#32 else 1#32 := by
  have h1 := ux.isLt
  have e : (ux >>> 31).toNat = ux.toNat / 2147483648 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (0x80000000#32).toNat = 2147483648 from rfl]
  split_ifs with h
  · apply BitVec.eq_of_toNat_eq
    rw [e, show (0#32).toNat = 0 from rfl]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [e, show (1#32).toNat = 1 from rfl]; omega

private theorem a00 : 0#32 &&& 0#32 = 0#32 := by decide
private theorem a01 : 0#32 &&& 1#32 = 0#32 := by decide
private theorem a10 : 1#32 &&& 0#32 = 0#32 := by decide
private theorem a11 : 1#32 &&& 1#32 = 1#32 := by decide

theorem tinyAbove1IR_evalM (m : IR.Mode) {ux : BitVec 32} (h : ¬ (ux &&& 0x7fffffff#32).toNat < (1#32).toNat) (x : Binary32) :
    tinyAbove1IR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = tinyAboveF ux := by
  simp only [tinyAbove1IR, Exp.evalM, Env.get]
  rw [s_eq]
  simp only [tinyAboveF, endsW, h, ↓reduceIte]
  split_ifs <;> simp only [BitVec.add_zero, BitVec.sub_zero, BitVec.sub_self]

theorem tinyBelow2IR_evalM (m : IR.Mode) (ux : BitVec 32) (x : Binary32) :
    tinyBelow2IR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = tinyBelowF ux := by
  simp only [tinyBelow2IR, tinyEndsIR, Exp.evalM, Env.get]
  rw [BitVec.ushiftRight_and_distrib, nz_eq, s_eq]
  simp only [tinyBelowF, endsW]
  split_ifs <;> simp only [a00, a01, a10, a11, BitVec.sub_zero, BitVec.sub_self]

end Mathri.Asinh.Tab
