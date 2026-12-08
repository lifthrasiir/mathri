/-
The word arithmetic of the `log2` reductions, binary32 and binary64 alike: for the word `ix` of a
normal positive binary64 and `u = ix + (2^62 - OFF)`,

    kk = ⌊u/2^52⌋,  j = ⌊u/2^45⌋ mod 128,  zw = ix - kk·2^52 + 2^62

where `zw` lies in the `j`-th of the 128 runs of `2^45` words from `OFF`, and the binary64 of word
`zw` is that of `ix` times `2^(1024 - kk)` (`l2_red_word`). Everything is read off the words, through
`wordAbs`.
-/
import Mathri.F64.Scale

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The word of `0.70052…`, the bottom of the range of `z`: the interval of index `76` is centred
on `1`. -/
def wOff : Nat := 0x3fe66aaaaaaaaaab

/-- `2^62 - OFF`: adding it to the word of `x` puts `k + 1024` in the top bits. -/
def wAdd : BitVec 64 := BitVec.ofNat 64 (2 ^ 62 - wOff)

/-- `2^62 - OFF`. -/
theorem wAdd_toNat : wAdd.toNat = 7201068154180949 := by decide

/-- **The word arithmetic of the reduction.** -/
theorem l2_bits (ix : ℕ) (h2 : ix < 2047 * 2 ^ 52) :
    ((BitVec.ofNat 64 ix + wAdd) >>> 52).toNat = (ix + 7201068154180949) / 2 ^ 52 ∧
      (((BitVec.ofNat 64 ix + wAdd) >>> 45).setWidth 32).toNat % 128 =
        (ix + 7201068154180949) % 2 ^ 52 / 2 ^ 45 ∧
      (BitVec.ofNat 64 ix - (((BitVec.ofNat 64 ix + wAdd) >>> 52) <<< 52) +
        0x4000000000000000#64).toNat = (ix + 7201068154180949) % 2 ^ 52 + wOff := by
  have hu : (BitVec.ofNat 64 ix + wAdd).toNat = ix + 7201068154180949 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, wAdd_toNat]; omega
  have hk : ((BitVec.ofNat 64 ix + wAdd) >>> 52).toNat = (ix + 7201068154180949) / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
  refine ⟨hk, ?_, ?_⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, hk, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, show (0x4000000000000000#64).toNat = 4611686018427387904 from rfl]
    unfold wOff
    have : (ix + 7201068154180949) / 2 ^ 52 * 2 ^ 52 + (ix + 7201068154180949) % 2 ^ 52 =
      ix + 7201068154180949 := Nat.div_add_mod' _ _
    have hq : (ix + 7201068154180949) / 2 ^ 52 < 2049 := by omega
    have e1 : (ix + 7201068154180949) / 2 ^ 52 * 2 ^ 52 % 2 ^ 64 =
        (ix + 7201068154180949) / 2 ^ 52 * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have e2 : ix % 2 ^ 64 = ix := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    omega

/-- Moving `n·2^52` between words scales `wordAbs` by `2^n`. -/
theorem wordAbs_shift (a n : ℕ) : wordAbs (a + n * 2 ^ 52) = wordAbs a * 2 ^ (n : ℤ) := by
  unfold wordAbs
  have e1 : (a + n * 2 ^ 52) % 2 ^ 52 = a % 2 ^ 52 := by omega
  have e2 : (a + n * 2 ^ 52) / 2 ^ 52 = a / 2 ^ 52 + n := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; push_cast; ring

/-- **The reduction**, on the word of a normal positive binary64. -/
theorem l2_red_word (ix : ℕ) (h2 : ix < 2047 * 2 ^ 52) :
    ∃ q j zw : ℕ, q * 2 ^ 52 ≤ ix + 7201068154180949 ∧ ix + 7201068154180949 < (q + 1) * 2 ^ 52 ∧
      j < 128 ∧ wOff + j * 2 ^ 45 ≤ zw ∧ zw < wOff + (j + 1) * 2 ^ 45 ∧
      ((BitVec.ofNat 64 ix + wAdd) >>> 52).toNat = q ∧
      (((BitVec.ofNat 64 ix + wAdd) >>> 45).setWidth 32).toNat % 128 = j ∧
      (BitVec.ofNat 64 ix - (((BitVec.ofNat 64 ix + wAdd) >>> 52) <<< 52) +
        0x4000000000000000#64).toNat = zw ∧
      wordAbs zw * 2 ^ ((q : ℤ) - 1024) = wordAbs ix := by
  obtain ⟨hk, hj, hz⟩ := l2_bits _ h2
  generalize hq : (ix + 7201068154180949) / 2 ^ 52 = q at hk
  generalize hrem : (ix + 7201068154180949) % 2 ^ 52 = rem at hj hz
  have hqr : q * 2 ^ 52 + rem = ix + 7201068154180949 := by
    rw [← hq, ← hrem]; exact Nat.div_add_mod' _ _
  have hr52 : rem < 2 ^ 52 := by rw [← hrem]; exact Nat.mod_lt _ (by norm_num)
  have hoff : wOff = 4604484950273206955 := rfl
  refine ⟨q, rem / 2 ^ 45, rem + wOff, by omega, by omega, by omega, by omega, by omega, hk, hj,
    hz, ?_⟩
  by_cases hq3 : 1024 ≤ q
  · have hix : ix = (rem + wOff) + (q - 1024) * 2 ^ 52 := by omega
    rw [hix, wordAbs_shift, Nat.cast_sub hq3]; push_cast; rfl
  · have hix : rem + wOff = ix + (1024 - q) * 2 ^ 52 := by omega
    rw [hix, wordAbs_shift, Nat.cast_sub (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
    push_cast
    rw [show (1024 : ℤ) - q + (q - 1024) = 0 by ring, zpow_zero, mul_one]

end Mathri.Log2
