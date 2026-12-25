/-
The reduction of the binary32 tier `p5` of the logarithms (`Mathri.Log.F32.PnFn`): `x = 2^(kk-128)·z`
on the word of a positive normal `x`, 256 intervals of `2^15` words for `z`.

The middle of the `j`-th interval is the word `zw + 2^14` with its low 15 bits cleared
(`lt_center`): a number of at most 9 bits, and `1` for `j = 153`. So `z - c` is exact (`lt_sub`), and the
FMA-free program needs no table of the `c`.
-/
module

public import Mathri.Log2.F32.P1.Red
public import Mathri.Log2.F32.P1.Table
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Log.LT

open Mathri.F32 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The word of `0.70019…`, the bottom of the range of `z`. -/
def wOffT : Nat := 0x3f334000

/-- `2^30 - OFF`. -/
def wAddT : BitVec 32 := 0x00ccc000#32

/-- The word of the middle of the `i`-th interval. -/
def wMidT (i : ℕ) : ℕ := wOffT + i * 2 ^ 15 + 2 ^ 14

/-- Moving `n·2^23` between words scales `wordAbs32` by `2^n`. -/
private theorem wordAbs32_shift (a n : ℕ) : wordAbs32 (a + n * 2 ^ 23) = wordAbs32 a * 2 ^ (n : ℤ) := by
  unfold wordAbs32
  have e1 : (a + n * 2 ^ 23) % 2 ^ 23 = a % 2 ^ 23 := by omega
  have e2 : (a + n * 2 ^ 23) / 2 ^ 23 = a / 2 ^ 23 + n := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; push_cast; ring

/-- **The word arithmetic of the reduction.** -/
private theorem lt_bits (ix : ℕ) (h2 : ix < 0x7f800000) :
    ((BitVec.ofNat 32 ix + wAddT) >>> 23).toNat = (ix + 0xccc000) / 2 ^ 23 ∧
      ((BitVec.ofNat 32 ix + wAddT) >>> 15).toNat % 256 = (ix + 0xccc000) % 2 ^ 23 / 2 ^ 15 ∧
      (BitVec.ofNat 32 ix - (((BitVec.ofNat 32 ix + wAddT) >>> 23) <<< 23) + 0x40000000#32).toNat =
        (ix + 0xccc000) % 2 ^ 23 + wOffT := by
  have hu : (BitVec.ofNat 32 ix + wAddT).toNat = ix + 0xccc000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wAddT.toNat = 0xccc000 from rfl]; omega
  have hk : ((BitVec.ofNat 32 ix + wAddT) >>> 23).toNat = (ix + 0xccc000) / 2 ^ 23 := by
    rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
  refine ⟨hk, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, hk, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, show (0x40000000#32).toNat = 1073741824 from rfl]
    unfold wOffT
    have : (ix + 0xccc000) / 2 ^ 23 * 2 ^ 23 + (ix + 0xccc000) % 2 ^ 23 = ix + 0xccc000 :=
      Nat.div_add_mod' _ _
    have hq : (ix + 0xccc000) / 2 ^ 23 < 257 := by omega
    have e1 : (ix + 0xccc000) / 2 ^ 23 * 2 ^ 23 % 2 ^ 32 = (ix + 0xccc000) / 2 ^ 23 * 2 ^ 23 :=
      Nat.mod_eq_of_lt (by omega)
    have e2 : ix % 2 ^ 32 = ix := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    omega

/-- **The reduction**, on the word of a positive normal binary32. -/
theorem lt_red_word (ix : ℕ) (h1 : 2 ^ 23 ≤ ix) (h2 : ix < 0x7f800000) :
    ∃ q j zw : ℕ, 2 ≤ q ∧ q ≤ 256 ∧ j < 256 ∧ wOffT + j * 2 ^ 15 ≤ zw ∧
      zw < wOffT + (j + 1) * 2 ^ 15 ∧
      ((BitVec.ofNat 32 ix + wAddT) >>> 23).toNat = q ∧
      ((BitVec.ofNat 32 ix + wAddT) >>> 15).toNat % 256 = j ∧
      (BitVec.ofNat 32 ix - (((BitVec.ofNat 32 ix + wAddT) >>> 23) <<< 23) + 0x40000000#32).toNat =
        zw ∧
      wordAbs32 zw * 2 ^ ((q : ℤ) - 128) = wordAbs32 ix := by
  obtain ⟨hk, hj, hz⟩ := lt_bits _ h2
  generalize hq : (ix + 0xccc000) / 2 ^ 23 = q at hk
  generalize hrem : (ix + 0xccc000) % 2 ^ 23 = rem at hj hz
  have hqr : q * 2 ^ 23 + rem = ix + 0xccc000 := by
    rw [← hq, ← hrem]; exact Nat.div_add_mod' _ _
  have hr23 : rem < 2 ^ 23 := by rw [← hrem]; exact Nat.mod_lt _ (by norm_num)
  have hoff : wOffT = 1060323328 := rfl
  refine ⟨q, rem / 2 ^ 15, rem + wOffT, by omega, by omega, by omega, by omega, by omega, hk, hj,
    hz, ?_⟩
  by_cases hq3 : 128 ≤ q
  · have hix : ix = (rem + wOffT) + (q - 128) * 2 ^ 23 := by omega
    rw [hix, wordAbs32_shift, Nat.cast_sub hq3]; push_cast; rfl
  · have hix : rem + wOffT = ix + (128 - q) * 2 ^ 23 := by omega
    rw [hix, wordAbs32_shift, Nat.cast_sub (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
    push_cast
    rw [show (128 : ℤ) - q + (q - 128) = 0 by ring, zpow_zero, mul_one]

/-! ## The middles -/

/-- **The middle of the interval of `zw`.** -/
theorem lt_center {zw j : ℕ} (hj : j < 256) (h1 : wOffT + j * 2 ^ 15 ≤ zw)
    (h2 : zw < wOffT + (j + 1) * 2 ^ 15) :
    ((BitVec.ofNat 32 zw + 0x4000#32) &&& 0xffff8000#32).toNat = wMidT j := by
  have hoff : wOffT = 1060323328 := rfl
  have e : (BitVec.ofNat 32 zw + 0x4000#32).toNat = zw + 16384 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0x4000#32).toNat = 16384 from rfl]; omega
  have m : ∀ w : BitVec 32, w &&& 0xffff8000#32 = (w >>> 15) <<< 15 := fun w => by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    interval_cases i <;> simp [BitVec.getLsbD_eq_getElem]
  rw [m, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  unfold wMidT
  omega

/-- A binary32 number of `[1/2, 2)` is a multiple of `2^-24`. -/
private theorem half_int {z : ℝ} (hg : OnGrid z) (h : 1 / 2 ≤ z) : ∃ n : ℤ, z = n * 2 ^ (-24 : ℤ) := by
  obtain ⟨n, hn⟩ := exists_int_of_le hg (-1) (by
    rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  exact ⟨n, by rw [hn]; norm_num⟩

/-- **`z - c` is a binary32**. -/
theorem lt_sub {z c : ℝ} (hz : OnGrid z) (hc : OnGrid c) (z1 : 1 / 2 ≤ z) (c1 : 1 / 2 ≤ c)
    (h : |z - c| ≤ 1 / 4) : OnGrid (z - c) := by
  obtain ⟨n, hn⟩ := half_int hz z1
  obtain ⟨m, hm⟩ := half_int hc c1
  have e : z - c = ((n - m : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by rw [hn, hm]; push_cast; ring
  rw [e]
  refine onGrid_of_int _ _ ?_ (by norm_num)
  have : |((n - m : ℤ) : ℝ)| < 2 ^ 24 := by
    have e2 : ((n - m : ℤ) : ℝ) = 2 ^ 24 * (z - c) := by
      rw [e, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; ring
    rw [e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)]
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2 ^ 24); linarith only [this]
  exact_mod_cast this

end Mathri.Log.LT
