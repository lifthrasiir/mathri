/-
**The low 128 bits of `M·R·R`** from 64-bit products of 32-bit halves (`mrrHi`, `mrrLo`): the
exact tests of the binary64 algebraic functions (`rsqrt`: `M·B² - 2^160`; `cbrt`: `B³ - M·2^107`)
compare a product of about 160 bits with a power of two, which agree to far fewer than 128 bits,
so the difference is exact modulo `2^128`. The IR has only the low 64 bits of a product.

`mrr_spec`: `mulHi M (sqHi R) (sqLo R)·2^64 + mulLo M (sqLo R) = M·R·R mod 2^128` for
`M, R < 2^55`; `mrrIR` computes the pair, `mrrIR_evalM`. The high word is then read as signed,
and shifted right arithmetically: `asr`, through the offset `2^63` (`asr_toInt`), as the IR has only
logical shifts.
-/
module

public import Mathri.IR
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.F64

/-- `R²` as two words: the high word. -/
def sqHi (R : BitVec 64) : BitVec 64 :=
  let R1 := R >>> 32
  let R0 := R &&& 0xffffffff#64
  let a := R0 * R0
  let c := R1 * R0
  let lo1 := a + (c <<< 33)
  R1 * R1 + (c >>> 31) + (if lo1.toNat < a.toNat then 1#64 else 0#64)

/-- `R²` as two words: the low word. -/
def sqLo (R : BitVec 64) : BitVec 64 :=
  let R1 := R >>> 32
  let R0 := R &&& 0xffffffff#64
  R0 * R0 + ((R1 * R0) <<< 33)

/-- `M·(H·2^64 + L) mod 2^128`: the high word. -/
def mulHi (M H L : BitVec 64) : BitVec 64 :=
  let M1 := M >>> 32
  let M0 := M &&& 0xffffffff#64
  let L1 := L >>> 32
  let L0 := L &&& 0xffffffff#64
  let p00 := M0 * L0
  let p01 := M0 * L1
  let p10 := M1 * L0
  let mid := (p00 >>> 32) + (p01 &&& 0xffffffff#64) + (p10 &&& 0xffffffff#64)
  M1 * L1 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32) + M * H

/-- `M·(H·2^64 + L) mod 2^128`: the low word. -/
def mulLo (M L : BitVec 64) : BitVec 64 :=
  let M1 := M >>> 32
  let M0 := M &&& 0xffffffff#64
  let L1 := L >>> 32
  let L0 := L &&& 0xffffffff#64
  let p00 := M0 * L0
  let p01 := M0 * L1
  let p10 := M1 * L0
  let mid := (p00 >>> 32) + (p01 &&& 0xffffffff#64) + (p10 &&& 0xffffffff#64)
  (p00 &&& 0xffffffff#64) + (mid <<< 32)

private theorem and_lo (x : BitVec 64) : (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem sq_nat (R : ℕ) (hR : R < 2 ^ 55) :
    (sqHi (BitVec.ofNat 64 R)).toNat * 2 ^ 64 + (sqLo (BitVec.ofNat 64 R)).toNat = R * R := by
  have hR64 : R < 2 ^ 64 := lt_trans hR (by norm_num)
  set R1 := R / 2 ^ 32
  set R0 := R % 2 ^ 32
  have hR1 : R1 < 2 ^ 23 := by omega
  have hR0 : R0 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have ha : R0 * R0 < 2 ^ 64 := by
    calc R0 * R0 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hR0 hR0
      _ = 2 ^ 64 := by norm_num
  have hc : R1 * R0 < 2 ^ 55 := by
    calc R1 * R0 < 2 ^ 23 * 2 ^ 32 := Nat.mul_lt_mul'' hR1 hR0
      _ = 2 ^ 55 := by norm_num
  have hh : R1 * R1 < 2 ^ 46 := by
    calc R1 * R1 < 2 ^ 23 * 2 ^ 23 := Nat.mul_lt_mul'' hR1 hR1
      _ = 2 ^ 46 := by norm_num
  have e1 : R * R = R1 * R1 * 2 ^ 64 + R1 * R0 * 2 ^ 33 + R0 * R0 := by
    have : R = R1 * 2 ^ 32 + R0 := (Nat.div_add_mod' R (2 ^ 32)).symm
    calc R * R = (R1 * 2 ^ 32 + R0) * (R1 * 2 ^ 32 + R0) := by rw [← this]
      _ = _ := by ring
  have t1 : (BitVec.ofNat 64 R >>> 32).toNat = R1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hR64, Nat.shiftRight_eq_div_pow]
  have t0 : (BitVec.ofNat 64 R &&& 0xffffffff#64).toNat = R0 := by
    rw [and_lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hR64]
  have ta : ((BitVec.ofNat 64 R &&& 0xffffffff#64) * (BitVec.ofNat 64 R &&& 0xffffffff#64)).toNat =
      R0 * R0 := by
    rw [BitVec.toNat_mul, t0, Nat.mod_eq_of_lt ha]
  have tc : ((BitVec.ofNat 64 R >>> 32) * (BitVec.ofNat 64 R &&& 0xffffffff#64)).toNat = R1 * R0 := by
    rw [BitVec.toNat_mul, t1, t0, Nat.mod_eq_of_lt (lt_trans hc (by norm_num))]
  have th : ((BitVec.ofNat 64 R >>> 32) * (BitVec.ofNat 64 R >>> 32)).toNat = R1 * R1 := by
    rw [BitVec.toNat_mul, t1, Nat.mod_eq_of_lt (lt_trans hh (by norm_num))]
  have tsh : (((BitVec.ofNat 64 R >>> 32) * (BitVec.ofNat 64 R &&& 0xffffffff#64)) <<< 33).toNat =
      R1 * R0 * 2 ^ 33 % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, tc, Nat.shiftLeft_eq]
  have tsr : (((BitVec.ofNat 64 R >>> 32) * (BitVec.ofNat 64 R &&& 0xffffffff#64)) >>> 31).toNat =
      R1 * R0 / 2 ^ 31 := by
    rw [BitVec.toNat_ushiftRight, tc, Nat.shiftRight_eq_div_pow]
  have tlo : (sqLo (BitVec.ofNat 64 R)).toNat = (R0 * R0 + R1 * R0 * 2 ^ 33 % 2 ^ 64) % 2 ^ 64 := by
    unfold sqLo; simp only
    rw [BitVec.toNat_add, ta, tsh]
  have hcar : (if ((BitVec.ofNat 64 R &&& 0xffffffff#64) * (BitVec.ofNat 64 R &&& 0xffffffff#64) +
        ((BitVec.ofNat 64 R >>> 32) * (BitVec.ofNat 64 R &&& 0xffffffff#64)) <<< 33).toNat <
        ((BitVec.ofNat 64 R &&& 0xffffffff#64) * (BitVec.ofNat 64 R &&& 0xffffffff#64)).toNat
        then 1#64 else 0#64).toNat =
      if 2 ^ 64 ≤ R0 * R0 + R1 * R0 * 2 ^ 33 % 2 ^ 64 then 1 else 0 := by
    have hl : ((BitVec.ofNat 64 R &&& 0xffffffff#64) * (BitVec.ofNat 64 R &&& 0xffffffff#64) +
        ((BitVec.ofNat 64 R >>> 32) * (BitVec.ofNat 64 R &&& 0xffffffff#64)) <<< 33).toNat =
        (R0 * R0 + R1 * R0 * 2 ^ 33 % 2 ^ 64) % 2 ^ 64 := by
      rw [BitVec.toNat_add, ta, tsh]
    rw [hl, ta]
    by_cases h : 2 ^ 64 ≤ R0 * R0 + R1 * R0 * 2 ^ 33 % 2 ^ 64
    · have hb : (R0 * R0 + R1 * R0 * 2 ^ 33 % 2 ^ 64) % 2 ^ 64 < R0 * R0 := by omega
      simp only [h, hb, ↓reduceIte]; rfl
    · have hb : ¬ (R0 * R0 + R1 * R0 * 2 ^ 33 % 2 ^ 64) % 2 ^ 64 < R0 * R0 := by omega
      simp only [h, hb, ↓reduceIte]; rfl
  unfold sqHi; simp only
  rw [tlo, BitVec.toNat_add, BitVec.toNat_add, th, tsr, hcar]
  generalize R0 * R0 = A at *
  generalize R1 * R0 = C at *
  generalize R1 * R1 = H at *
  split_ifs <;> omega

private theorem mul_nat (M H L : ℕ) (hM : M < 2 ^ 55) (hL : L < 2 ^ 64) :
    (mulHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 H) (BitVec.ofNat 64 L)).toNat * 2 ^ 64 +
      (mulLo (BitVec.ofNat 64 M) (BitVec.ofNat 64 L)).toNat = M * (H * 2 ^ 64 + L) % 2 ^ 128 := by
  have hM64 : M < 2 ^ 64 := lt_trans hM (by norm_num)
  set M1 := M / 2 ^ 32
  set M0 := M % 2 ^ 32
  set L1 := L / 2 ^ 32
  set L0 := L % 2 ^ 32
  have hM1 : M1 < 2 ^ 23 := by omega
  have hM0 : M0 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hL1 : L1 < 2 ^ 32 := by omega
  have hL0 : L0 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have b00 : M0 * L0 < 2 ^ 64 := by
    calc M0 * L0 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hM0 hL0
      _ = 2 ^ 64 := by norm_num
  have b01 : M0 * L1 < 2 ^ 64 := by
    calc M0 * L1 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hM0 hL1
      _ = 2 ^ 64 := by norm_num
  have b10 : M1 * L0 < 2 ^ 55 := by
    calc M1 * L0 < 2 ^ 23 * 2 ^ 32 := Nat.mul_lt_mul'' hM1 hL0
      _ = 2 ^ 55 := by norm_num
  have b11 : M1 * L1 < 2 ^ 55 := by
    calc M1 * L1 < 2 ^ 23 * 2 ^ 32 := Nat.mul_lt_mul'' hM1 hL1
      _ = 2 ^ 55 := by norm_num
  have e1 : M * L = M1 * L1 * 2 ^ 64 + (M0 * L1 + M1 * L0) * 2 ^ 32 + M0 * L0 := by
    have hm : M = M1 * 2 ^ 32 + M0 := (Nat.div_add_mod' M (2 ^ 32)).symm
    have hl : L = L1 * 2 ^ 32 + L0 := (Nat.div_add_mod' L (2 ^ 32)).symm
    calc M * L = (M1 * 2 ^ 32 + M0) * (L1 * 2 ^ 32 + L0) := by rw [← hm, ← hl]
      _ = _ := by ring
  have e2 : M * (H * 2 ^ 64 + L) = M * H * 2 ^ 64 + M * L := by ring
  have tM1 : (BitVec.ofNat 64 M >>> 32).toNat = M1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM64, Nat.shiftRight_eq_div_pow]
  have tM0 : (BitVec.ofNat 64 M &&& 0xffffffff#64).toNat = M0 := by
    rw [and_lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM64]
  have tL1 : (BitVec.ofNat 64 L >>> 32).toNat = L1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.shiftRight_eq_div_pow]
  have tL0 : (BitVec.ofNat 64 L &&& 0xffffffff#64).toNat = L0 := by
    rw [and_lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have t00 : ((BitVec.ofNat 64 M &&& 0xffffffff#64) * (BitVec.ofNat 64 L &&& 0xffffffff#64)).toNat =
      M0 * L0 := by rw [BitVec.toNat_mul, tM0, tL0, Nat.mod_eq_of_lt b00]
  have t01 : ((BitVec.ofNat 64 M &&& 0xffffffff#64) * (BitVec.ofNat 64 L >>> 32)).toNat =
      M0 * L1 := by rw [BitVec.toNat_mul, tM0, tL1, Nat.mod_eq_of_lt b01]
  have t10 : ((BitVec.ofNat 64 M >>> 32) * (BitVec.ofNat 64 L &&& 0xffffffff#64)).toNat =
      M1 * L0 := by rw [BitVec.toNat_mul, tM1, tL0, Nat.mod_eq_of_lt (lt_trans b10 (by norm_num))]
  have t11 : ((BitVec.ofNat 64 M >>> 32) * (BitVec.ofNat 64 L >>> 32)).toNat =
      M1 * L1 := by rw [BitVec.toNat_mul, tM1, tL1, Nat.mod_eq_of_lt (lt_trans b11 (by norm_num))]
  have tMH : (BitVec.ofNat 64 M * BitVec.ofNat 64 H).toNat = M * (H % 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM64]
  unfold mulHi mulLo; simp only
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, and_lo,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, t00, t01, t10, t11, tMH]
  rw [e2, e1]
  have eMH : M * H * 2 ^ 64 % 2 ^ 128 = M * (H % 2 ^ 64) % 2 ^ 64 * 2 ^ 64 := by
    rw [show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mul_mod_mul_right,
      Nat.mul_mod M (H % 2 ^ 64), Nat.mod_mod, ← Nat.mul_mod]
  generalize M0 * L0 = p00 at *
  generalize M0 * L1 = p01 at *
  generalize M1 * L0 = p10 at *
  generalize M1 * L1 = p11 at *
  generalize M * (H % 2 ^ 64) % 2 ^ 64 = q at *
  generalize M * H = mh at *
  omega

/-- **`M·R·R mod 2^128` in two words**, for `M, R < 2^55`. -/
theorem mrr_spec (M R : ℕ) (hM : M < 2 ^ 55) (hR : R < 2 ^ 55) :
    (mulHi (BitVec.ofNat 64 M) (sqHi (BitVec.ofNat 64 R)) (sqLo (BitVec.ofNat 64 R))).toNat * 2 ^ 64 +
      (mulLo (BitVec.ofNat 64 M) (sqLo (BitVec.ofNat 64 R))).toNat = M * R * R % 2 ^ 128 := by
  have h := sq_nat R hR
  have hlo := (sqLo (BitVec.ofNat 64 R)).isLt
  have e : sqLo (BitVec.ofNat 64 R) = BitVec.ofNat 64 (sqLo (BitVec.ofNat 64 R)).toNat := by simp
  have e' : sqHi (BitVec.ofNat 64 R) = BitVec.ofNat 64 (sqHi (BitVec.ofNat 64 R)).toNat := by simp
  rw [e, e', mul_nat M _ _ hM hlo, h, mul_assoc]

open Mathri.IR in
/-- The pair `(hi, lo)` of `M·R·R mod 2^128`, of the parameters `[M, R]` (context `[R, M]`). -/
def mrrIR : Exp [.u64, .u64] (.tup [.u64, .u64]) :=
  .let_ (.shr (v# 0) 32)                                        -- R1: [R1, R, M]
  (.let_ (.and (v# 1) (.word 0xffffffff#64))                    -- R0: [R0, R1, R, M]
  (.let_ (.imul (v# 0) (v# 0))                                  -- a
  (.let_ (.imul (v# 2) (v# 1))                                  -- c: [c, a, R0, R1, R, M]
  (.let_ (.iadd (v# 1) (.shl (v# 0) 33))                        -- lo1: [lo1, c, a, R0, R1, R, M]
  (.let_ (.iadd (.iadd (.imul (v# 4) (v# 4)) (.shr (v# 1) 31))
      (.ite (.ult (v# 0) (v# 2)) (.word 1#64) (.word 0#64)))    -- hi1: [hi1, lo1, c, a, R0, R1, R, M]
  (.let_ (.shr (v# 7) 32)                                       -- M1
  (.let_ (.and (v# 8) (.word 0xffffffff#64))                    -- M0: [M0, M1, hi1, lo1, ...]
  (.let_ (.shr (v# 3) 32)                                       -- L1
  (.let_ (.and (v# 4) (.word 0xffffffff#64))                    -- L0: [L0, L1, M0, M1, hi1, lo1, ...]
  (.let_ (.imul (v# 2) (v# 0))                                  -- p00
  (.let_ (.imul (v# 3) (v# 2))                                  -- p01
  (.let_ (.imul (v# 5) (v# 2))                                  -- p10: [p10, p01, p00, L0, L1, M0, M1, hi1, ...]
  (.let_ (.iadd (.iadd (.shr (v# 2) 32) (.and (v# 1) (.word 0xffffffff#64)))
      (.and (v# 0) (.word 0xffffffff#64)))                      -- mid: [mid, p10, p01, p00, L0, L1, M0, M1, hi1, lo1, c, a, R0, R1, R, M]
  (.tcons (.iadd (.iadd (.iadd (.iadd (.imul (v# 7) (v# 5)) (.shr (v# 2) 32)) (.shr (v# 1) 32))
      (.shr (v# 0) 32)) (.imul (v# 15) (v# 8)))
    (.tcons (.iadd (.and (v# 3) (.word 0xffffffff#64)) (.shl (v# 0) 32)) .tnil)))))))))))))))

open Mathri.IR in
private theorem mrrIR_evalM' (m : Mode) (pool : Nat → FloatLib.Floats.Binary32) (M R : BitVec 64) :
    mrrIR.evalM m pool (.cons R (.cons M .nil)) =
      (mulHi M (sqHi R) (sqLo R), mulLo M (sqLo R), ()) := by
  simp only [mrrIR, Exp.evalM, Env.get, decide_eq_true_eq, mulHi, mulLo, sqHi, sqLo]

open Mathri.IR in
/-- `mrrIR` computes `(mulHi M (sqHi R) (sqLo R), mulLo M (sqLo R))`, at the type of a call's
body. -/
theorem mrrIR_evalM (m : Mode) (pool : Nat → FloatLib.Floats.Binary32) (M R : BitVec 64) :
    @Exp.evalM m pool ([Ty.u64, Ty.u64].reverseAux []) _ mrrIR (.cons R (.cons M .nil)) =
      (mulHi M (sqHi R) (sqLo R), mulLo M (sqLo R), ()) :=
  mrrIR_evalM' m pool M R

/-! ## The arithmetic shift right -/

/-- The arithmetic shift right of a word by `s`: shifted logically with the offset `2^63`. -/
def asr (a : BitVec 64) (s : Nat) : BitVec 64 :=
  ((a + 0x8000000000000000#64) >>> s) - (0x8000000000000000#64 >>> s)

/-- **`asr` divides the signed value by `2^s`, rounding down.** -/
theorem asr_toInt (a : BitVec 64) {s : Nat} (hs : s ≤ 63) : (asr a s).toInt = a.toInt / 2 ^ s := by
  have hq : (2 : ℕ) ^ 63 = 2 ^ (63 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  have hq0 : 0 < (2 : ℕ) ^ s := by positivity
  have h63 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hc : (0x8000000000000000#64 >>> s).toNat = 2 ^ (63 - s) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h63, hq, Nat.mul_div_cancel _ hq0]
  have ha : ((a + 0x8000000000000000#64) >>> s).toNat = (a.toNat + 2 ^ 63) % 2 ^ 64 / 2 ^ s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, h63]
  have ht := BitVec.toInt_eq_toNat_cond a
  have hlt := a.isLt
  have hK : 2 ^ (63 - s) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h64 : 2 ^ (64 - s) = 2 * 2 ^ (63 - s) := by rw [← pow_succ']; congr 1; omega
  have hNs : (a.toNat + 2 ^ 63) % 2 ^ 64 / 2 ^ s < 2 ^ (64 - s) := by
    rw [Nat.div_lt_iff_lt_mul hq0, ← pow_add, show 64 - s + s = 64 by omega]
    exact Nat.mod_lt _ (by norm_num)
  -- the offset value `N` is `a.toInt + 2^63`
  have hNi : (((a.toNat + 2 ^ 63) % 2 ^ 64 : ℕ) : ℤ) = a.toInt + 2 ^ 63 := by
    rw [ht]; split_ifs with h <;> push_cast <;> omega
  have hint : (((a.toNat + 2 ^ 63) % 2 ^ 64 / 2 ^ s : ℕ) : ℤ) - (2 ^ (63 - s) : ℕ) =
      a.toInt / 2 ^ s := by
    have hq' : (2 : ℤ) ^ 63 = 2 ^ (63 - s) * 2 ^ s := by exact_mod_cast hq
    rw [Int.natCast_div, hNi, hq']; push_cast
    rw [Int.add_mul_ediv_right _ _ (by positivity)]; ring
  rw [asr, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, ha, hc, ← hint]
  generalize (a.toNat + 2 ^ 63) % 2 ^ 64 / 2 ^ s = X at hNs ⊢
  generalize 2 ^ (63 - s) = K at hK h64 hNs ⊢
  rw [h64] at hNs
  split_ifs with h
  · rw [show (2 ^ 64 - K + X) % 2 ^ 64 = X - K by omega]; push_cast [show K ≤ X by omega]; ring
  · rw [show (2 ^ 64 - K + X) % 2 ^ 64 = 2 ^ 64 - K + X by omega]
    have hK' : K ≤ 2 ^ 64 := by omega
    rw [Nat.cast_add, Nat.cast_sub hK']; push_cast; ring

open Mathri.IR in
/-- `asr` in MathriIR. -/
def asrIR {Γ : List Ty} (a : Exp Γ .u64) (s : Nat) : Exp Γ .u64 :=
  .isub (.shr (.iadd a (.word 0x8000000000000000#64)) s) (.word (0x8000000000000000#64 >>> s))

end Mathri.F64
