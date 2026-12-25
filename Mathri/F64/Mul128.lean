/-
**The low 128 bits of `M·R·R`** from the low and high words of 64-bit products (`imul`,
`umulhi`): the exact tests of the binary64 algebraic functions (`rsqrt`: `M·B² - 2^160`; `cbrt`:
`B³ - M·2^107`) compare a product of about 160 bits with a power of two, which agree to far fewer
than 128 bits, so the difference is exact modulo `2^128`.

`mrr_spec`: `mulHi M (sqHi R) (sqLo R)·2^64 + mulLo M (sqLo R) = M·R·R mod 2^128` for
`M, R < 2^64`; `mrrIR` computes the pair, `mrrIR_evalM`. The high word is then read as signed,
and shifted right arithmetically: `asr`, through the offset `2^63` (`asr_toInt`), as the IR has only
logical shifts.
-/
module

public import Mathri.IR
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.F64

/-- The high word of the 128-bit product `a·b` (`Exp.umulhi`). -/
def umulhi (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

/-- `R²` as two words: the high word. -/
def sqHi (R : BitVec 64) : BitVec 64 := umulhi R R

/-- `R²` as two words: the low word. -/
def sqLo (R : BitVec 64) : BitVec 64 := R * R

/-- `M·(H·2^64 + L) mod 2^128`: the high word. -/
def mulHi (M H L : BitVec 64) : BitVec 64 := umulhi M L + M * H

/-- `M·(H·2^64 + L) mod 2^128`: the low word. -/
def mulLo (M L : BitVec 64) : BitVec 64 := M * L

private theorem sq_nat (R : ℕ) (hR : R < 2 ^ 64) :
    (sqHi (BitVec.ofNat 64 R)).toNat * 2 ^ 64 + (sqLo (BitVec.ofNat 64 R)).toNat = R * R := by
  have hRR : R * R < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hR hR
  simp only [sqHi, sqLo, umulhi, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hR]
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hRR)]
  exact Nat.div_add_mod' (R * R) (2 ^ 64)

private theorem words_nat (P Q : ℕ) :
    ((P / 2 ^ 64 + Q % 2 ^ 64) % 2 ^ 64) * 2 ^ 64 + P % 2 ^ 64 = (Q * 2 ^ 64 + P) % 2 ^ 128 := by
  omega

private theorem mul_nat (M H L : ℕ) (hM : M < 2 ^ 64) (hL : L < 2 ^ 64) :
    (mulHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 H) (BitVec.ofNat 64 L)).toNat * 2 ^ 64 +
      (mulLo (BitVec.ofNat 64 M) (BitVec.ofNat 64 L)).toNat = M * (H * 2 ^ 64 + L) % 2 ^ 128 := by
  have hML : M * L < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hM hL
  simp only [mulHi, mulLo, umulhi, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hL]
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hML)]
  have e : M * (H * 2 ^ 64 + L) = M * H * 2 ^ 64 + M * L := by ring
  have hmh : M * (H % 2 ^ 64) % 2 ^ 64 = M * H % 2 ^ 64 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [e, hmh]
  exact words_nat _ _

/-- **`M·R·R mod 2^128` in two words**, for `M, R < 2^64`. -/
theorem mrr_spec (M R : ℕ) (hM : M < 2 ^ 64) (hR : R < 2 ^ 64) :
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
  .note (.rem "M*R*R mod 2^128 as (hi, lo), from the 64-bit halves of R*R.") <|
  .let_ "r2lo" (.imul (v# 0) (v# 0))                               -- R²'s low word: [L, R, M]
  (.tcons (.iadd (.umulhi (v# 2) (v# 0)) (.imul (v# 2) (.umulhi (v# 1) (v# 1))))
    (.tcons (.imul (v# 2) (v# 0)) .tnil))

open Mathri.IR in
private theorem mrrIR_evalM' (m : Mode) (pool : Nat → FloatLib.Floats.Binary32) (M R : BitVec 64) :
    mrrIR.evalM m pool (.cons R (.cons M .nil)) =
      (mulHi M (sqHi R) (sqLo R), mulLo M (sqLo R), ()) := by
  simp only [mrrIR, Exp.evalM, Env.get, mulHi, mulLo, sqHi, sqLo, umulhi]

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
