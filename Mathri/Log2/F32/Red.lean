/-
The reduction of the binary32 `log2` kernel: for a finite binary32 `x > 0` with binary64 word `ix`,
and `u = ix + (2^62 - OFF)`,

    kk = ⌊u/2^52⌋ = k + 1024,  j = ⌊u/2^45⌋ mod 128,  zw = ix - kk·2^52 + 2^62

where `zw` lies in the `j`-th of the 128 runs of `2^45` words from `OFF`, and the normal binary64 of
word `zw` is `x·2^-k` (`l2_red`). Everything is read off the words, through `wordAbs`.
-/
import Mathri.Log2.F32.Fn
import Mathri.F64.Scale

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A positive finite binary32 is at least `2^-149`. -/
theorem f32_pos_ge {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ F32.val x := by
  obtain ⟨m, e, hX, -, he⟩ := F32.onGrid_val hx
  rw [hX] at hpos ⊢
  have hm : 0 < m := by
    by_contra h
    push Not at h
    have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    have : (m : ℝ) * 2 ^ e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (by positivity)
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ m * 2 ^ e := mul_le_mul_of_nonneg_right hm1 (by positivity)

set_option maxRecDepth 8000 in
/-- The binary64 word of a positive finite binary32: normal, positive, with exponent field in
`[874, 1150]`, and worth `x`. -/
theorem l2_word {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    874 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (extF x) ∧
      ExecFloat.Binary.toNatBits (extF x) < 1151 * 2 ^ 52 ∧
      wordAbs (ExecFloat.Binary.toNatBits (extF x)) = F32.val x := by
  obtain ⟨hf, hv⟩ := ext_spec hx
  set ix := ExecFloat.Binary.toNatBits (extF x) with hix
  have hw := toNatBits_lt64 (extF x)
  have hlo := f32_pos_ge hx hpos
  have hhi := F32.abs_val_lt x hx
  rw [abs_of_pos hpos] at hhi
  have h0 : 2 ^ 52 ≤ ix % 2 ^ 63 := by
    by_contra h
    push Not at h
    have := abs_val_lt_of_word (x := extF x) h
    rw [hv, abs_of_pos hpos] at this
    have : (2 : ℝ) ^ (-149 : ℤ) < 2 ^ (-1022 : ℤ) := lt_of_le_of_lt hlo this
    exact absurd this (not_lt.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hs : ix < 2 ^ 63 := by
    by_contra h
    push Not at h
    have := (sign_word hf h0).2 h
    rw [hv] at this; linarith
  have hval : wordAbs ix = F32.val x := by
    rw [← hv, val_word hf h0, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul, Nat.mod_eq_of_lt hs]
  obtain ⟨b1, b2⟩ := wordAbs_bounds ix
  rw [hval] at b1 b2
  have e1 : (874 : ℤ) ≤ ((ix / 2 ^ 52 : ℕ) : ℤ) := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ (((ix / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-149 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd (b2.trans_le this) (not_lt.2 hlo)
  have e2 : ((ix / 2 ^ 52 : ℕ) : ℤ) ≤ 1150 := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (((ix / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd (hhi.trans_le this) (not_lt.2 b1)
  refine ⟨by omega, by omega, hval⟩

/-- `2^62 - OFF`. -/
theorem wAdd_toNat : wAdd.toNat = 7201068154180949 := by decide

/-- **The word arithmetic of the reduction.** -/
theorem l2_bits (ix : ℕ) (h1 : 874 * 2 ^ 52 ≤ ix) (h2 : ix < 1151 * 2 ^ 52) :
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
    have hq : (ix + 7201068154180949) / 2 ^ 52 < 1153 := by omega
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

set_option maxRecDepth 8000 in
/-- **The reduction.** -/
theorem l2_red {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    ∃ (k : ℤ) (j zw : ℕ), -150 ≤ k ∧ k ≤ 128 ∧ j < 128 ∧
      wOff + j * 2 ^ 45 ≤ zw ∧ zw < wOff + (j + 1) * 2 ^ 45 ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) + wAdd) >>> 52).toNat = k + 1024 ∧
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) + wAdd) >>> 45).setWidth 32).toNat %
        128 = j ∧
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) -
        (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) + wAdd) >>> 52) <<< 52) +
          0x4000000000000000#64).toNat = zw ∧
      wordAbs zw * 2 ^ k = F32.val x := by
  obtain ⟨h1, h2, hval⟩ := l2_word hx hpos
  obtain ⟨hk, hj, hz⟩ := l2_bits _ h1 h2
  generalize ExecFloat.Binary.toNatBits (extF x) = ix at h1 h2 hval hk hj hz
  generalize hq : (ix + 7201068154180949) / 2 ^ 52 = q at hk
  generalize hrem : (ix + 7201068154180949) % 2 ^ 52 = rem at hj hz
  have hqr : q * 2 ^ 52 + rem = ix + 7201068154180949 := by
    rw [← hq, ← hrem]; exact Nat.div_add_mod' _ _
  have hr52 : rem < 2 ^ 52 := by rw [← hrem]; exact Nat.mod_lt _ (by norm_num)
  have hq1 : 875 ≤ q := by omega
  have hq2 : q ≤ 1152 := by omega
  have hoff : wOff = 4604484950273206955 := rfl
  refine ⟨(q : ℤ) - 1024, rem / 2 ^ 45, rem + wOff, by omega, by omega, by omega,
    by omega, by omega, by rw [hk]; ring, hj, hz, ?_⟩
  rw [← hval]
  by_cases hq3 : 1024 ≤ q
  · have hix : ix = (rem + wOff) + (q - 1024) * 2 ^ 52 := by omega
    rw [hix, wordAbs_shift, Nat.cast_sub hq3]; push_cast; rfl
  · have hix : rem + wOff = ix + (1024 - q) * 2 ^ 52 := by omega
    rw [hix, wordAbs_shift, Nat.cast_sub (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
    push_cast
    rw [show (1024 : ℤ) - q + (q - 1024) = 0 by ring, zpow_zero, mul_one]

end Mathri.Log2
