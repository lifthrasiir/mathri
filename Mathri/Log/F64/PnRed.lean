/-
The reduction of the binary64 `pN` logarithms (`Mathri.Log.F64.PnKer`): for a normal `x > 0` of word
`ix` and `u = ix + (2^62 - OFF)`,

    kk = ⌊u/2^52⌋,  j = ⌊u/2^43⌋ mod 512,  zw = ix - kk·2^52 + 2^62

where `zw` lies in the `j`-th of the 512 runs of `2^43` words from `OFF`, and `x = 2^(kk - 1024)·z` for the
`z` of word `zw` (`ln_red`). It is the reduction of the binary64 `log2` (`Mathri.Log2.l64_red`) with four
times the intervals and an `OFF` that puts `1` in the middle of one of them, the 306th.

`kk - 1024` comes from the word `kk` as `ofBits(kk + 0x4330000000000000) - (2^52 + 1024)`, one exact
subtraction (`lnKf_spec`).
-/
module

public import Mathri.Log2.F64.P1.Fn
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.P1.Kernel
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The word of `0.70068…`, the bottom of the range of `z`. -/
def wOff9 : Nat := 0x3fe66c0000000000

/-- `2^62 - OFF`. -/
def wAdd9 : BitVec 64 := BitVec.ofNat 64 (2 ^ 62 - wOff9)

private theorem wAdd9_toNat : wAdd9.toNat = 7199602138677248 := by decide

/-- **The word arithmetic of the reduction.** -/
private theorem ln_bits (ix : ℕ) (h2 : ix < 2047 * 2 ^ 52) :
    ((BitVec.ofNat 64 ix + wAdd9) >>> 52).toNat = (ix + 7199602138677248) / 2 ^ 52 ∧
      (((BitVec.ofNat 64 ix + wAdd9) >>> 43).setWidth 32).toNat % 512 =
        (ix + 7199602138677248) % 2 ^ 52 / 2 ^ 43 ∧
      (BitVec.ofNat 64 ix - (((BitVec.ofNat 64 ix + wAdd9) >>> 52) <<< 52) +
        0x4000000000000000#64).toNat = (ix + 7199602138677248) % 2 ^ 52 + wOff9 := by
  have hu : (BitVec.ofNat 64 ix + wAdd9).toNat = ix + 7199602138677248 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, wAdd9_toNat]; omega
  have hk : ((BitVec.ofNat 64 ix + wAdd9) >>> 52).toNat = (ix + 7199602138677248) / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
  refine ⟨hk, ?_, ?_⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, hk, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, show (0x4000000000000000#64).toNat = 4611686018427387904 from rfl]
    unfold wOff9
    have : (ix + 7199602138677248) / 2 ^ 52 * 2 ^ 52 + (ix + 7199602138677248) % 2 ^ 52 =
      ix + 7199602138677248 := Nat.div_add_mod' _ _
    have hq : (ix + 7199602138677248) / 2 ^ 52 < 2049 := by omega
    have e1 : (ix + 7199602138677248) / 2 ^ 52 * 2 ^ 52 % 2 ^ 64 =
        (ix + 7199602138677248) / 2 ^ 52 * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have e2 : ix % 2 ^ 64 = ix := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    omega

/-- Moving `n·2^52` between words scales `wordAbs` by `2^n`. -/
private theorem wordAbs_shift (a n : ℕ) : wordAbs (a + n * 2 ^ 52) = wordAbs a * 2 ^ (n : ℤ) := by
  unfold wordAbs
  have e1 : (a + n * 2 ^ 52) % 2 ^ 52 = a % 2 ^ 52 := by omega
  have e2 : (a + n * 2 ^ 52) / 2 ^ 52 = a / 2 ^ 52 + n := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; push_cast; ring

/-- **The reduction** of a normal `x > 0`. -/
theorem ln_red {x : Binary64} (hx : Fin64 x) (h : 2 ^ (-1022 : ℤ) ≤ val x) :
    ∃ q j zw : ℕ, 2 ≤ q ∧ q ≤ 2048 ∧ j < 512 ∧ wOff9 + j * 2 ^ 43 ≤ zw ∧
      zw < wOff9 + (j + 1) * 2 ^ 43 ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52).toNat = q ∧
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 43).setWidth 32).toNat % 512 = j ∧
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) -
        (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52) <<< 52) +
          0x4000000000000000#64).toNat = zw ∧
      wordAbs zw * 2 ^ ((q : ℤ) - 1024) = val x := by
  obtain ⟨h1, h2, hval⟩ := l64_word hx h
  set ix := ExecFloat.Binary.toNatBits x
  obtain ⟨hk, hj, hz⟩ := ln_bits _ h2
  generalize hq : (ix + 7199602138677248) / 2 ^ 52 = q at hk
  generalize hrem : (ix + 7199602138677248) % 2 ^ 52 = rem at hj hz
  have hqr : q * 2 ^ 52 + rem = ix + 7199602138677248 := by
    rw [← hq, ← hrem]; exact Nat.div_add_mod' _ _
  have hr52 : rem < 2 ^ 52 := by rw [← hrem]; exact Nat.mod_lt _ (by norm_num)
  have hoff : wOff9 = 4604486416288710656 := rfl
  refine ⟨q, rem / 2 ^ 43, rem + wOff9, by omega, by omega, by omega, by omega, by omega, hk, hj,
    hz, ?_⟩
  rw [← hval]
  by_cases hq3 : 1024 ≤ q
  · have hix : ix = (rem + wOff9) + (q - 1024) * 2 ^ 52 := by omega
    rw [hix, wordAbs_shift, Nat.cast_sub hq3]; push_cast; rfl
  · have hix : rem + wOff9 = ix + (1024 - q) * 2 ^ 52 := by omega
    rw [hix, wordAbs_shift, Nat.cast_sub (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
    push_cast
    rw [show (1024 : ℤ) - q + (q - 1024) = 0 by ring, zpow_zero, mul_one]

/-! ## The exponent -/

/-- `kk - 1024` from the word `kk`. -/
def lnKf (kk : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (kk + 0x4330000000000000#64).toNat - d64 0x4330000000000400

private theorem kf_sub {kk : BitVec 64} (h : kk.toNat ≤ 2048) {w m : ℕ} (hm : m ≤ 1024)
    (hc : Fin64 (d64 w) ∧ val (d64 w) = 2 ^ 52 + m) :
    Fin64 (ExecFloat.Binary.ofNatBits (kk + 0x4330000000000000#64).toNat - d64 w) ∧
      val (ExecFloat.Binary.ofNatBits (kk + 0x4330000000000000#64).toNat - d64 w) =
        (((kk.toNat : ℤ) - m : ℤ) : ℝ) := by
  have hw : (kk + 0x4330000000000000#64).toNat = 0x4330000000000000 + kk.toNat := by
    rw [BitVec.toNat_add, show (0x4330000000000000#64).toNat = 0x4330000000000000 from rfl]; omega
  have hlt : 0x4330000000000000 + kk.toNat < 2 ^ 63 := by omega
  have hf : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (0x4330000000000000 + kk.toNat) :
      Binary64) = 0x4330000000000000 + kk.toNat :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have f1 : Fin64 (ExecFloat.Binary.ofNatBits (0x4330000000000000 + kk.toNat) : Binary64) :=
    (fin_iff_word64 _).2 (by rw [hf]; omega)
  have v1 : val (ExecFloat.Binary.ofNatBits (0x4330000000000000 + kk.toNat) : Binary64) =
      2 ^ 52 + kk.toNat := by
    rw [val_word f1 (by rw [hf]; omega), hf, ite_eq_left hlt, one_mul, Nat.mod_eq_of_lt hlt]
    unfold wordAbs
    rw [show (0x4330000000000000 + kk.toNat) / 2 ^ 52 = 1075 by omega,
      show (0x4330000000000000 + kk.toNat) % 2 ^ 52 = kk.toNat by omega]
    push_cast; norm_num
  obtain ⟨f2, v2⟩ := hc
  rw [hw]
  have hb : |((kk.toNat : ℤ) - m : ℤ)| < 2 ^ 53 := by rw [abs_lt]; constructor <;> omega
  have e : val (ExecFloat.Binary.ofNatBits (0x4330000000000000 + kk.toNat) : Binary64) -
      val (d64 w) = (((kk.toNat : ℤ) - m : ℤ) : ℝ) := by
    rw [v1, v2]; push_cast; ring
  have g : OnGrid ((((kk.toNat : ℤ) - m : ℤ) : ℝ)) := onGrid_int _ hb
  have f : Fin64 (ExecFloat.Binary.ofNatBits (0x4330000000000000 + kk.toNat) -
      d64 w) := sub_fin f1 f2 (by
    rw [e]
    have : |(((kk.toNat : ℤ) - m : ℤ) : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hb
    exact this.le.trans (by norm_num))
  exact ⟨f, by rw [sub_exact f (by rw [e]; exact g), e]⟩

/-- **The exponent is exact.** -/
theorem lnKf_spec {kk : BitVec 64} (h : kk.toNat ≤ 2048) :
    Fin64 (lnKf kk) ∧ val (lnKf kk) = (((kk.toNat : ℤ) - 1024 : ℤ) : ℝ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4330000000000400) (q := 2 ^ 52 + 1024) (by decide +kernel)
  exact_mod_cast kf_sub h (m := 1024) le_rfl ⟨f, by rw [v]; push_cast; ring⟩

/-- `kk` from the word `kk`, as `lnKf`. -/
def lnKf0 (kk : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (kk + 0x4330000000000000#64).toNat - d64 0x4330000000000000

theorem lnKf0_spec {kk : BitVec 64} (h : kk.toNat ≤ 2048) :
    Fin64 (lnKf0 kk) ∧ val (lnKf0 kk) = kk.toNat := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4330000000000000) (q := 2 ^ 52) (by decide +kernel)
  have := kf_sub h (m := 0) (by norm_num) ⟨f, by rw [v]; push_cast; ring⟩
  exact ⟨this.1, this.2.trans (by push_cast; ring)⟩

end Mathri.Log
