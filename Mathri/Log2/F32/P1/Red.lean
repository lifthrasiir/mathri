/-
The reduction of the binary32 `log2f_p1` and `logf_p1`, in binary32 words: for the word `ix` of a
positive normal binary32 and `u = ix + (2^30 - OFF)`,

    kk = ⌊u/2^23⌋ = k + 128,  j = ⌊u/2^16⌋ mod 128,  zw = ix - kk·2^23 + 2^30

where `zw` lies in the `j`-th of the 128 runs of `2^16` words from `OFF = 0x3f338000`, and the
binary32 of word `zw` is `x·2^-k` (`lq32_red`). The interval of index `76` is `[1 - 2^-9, 1 + 2^-8)`.
-/
module

public import Mathri.F32.Bits
public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The value of a positive normal binary32 word. -/
noncomputable def wordAbs32 (a : ℕ) : ℝ :=
  ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150)

/-- The word of `0.70093…`, the bottom of the range of `z`. -/
def wOff32 : Nat := 0x3f338000

/-- `2^30 - OFF`: adding it to the word of `x` puts `k + 128` in the top bits. -/
def wAdd32 : BitVec 32 := 0x00cc8000#32

/-- Moving `n·2^23` between words scales `wordAbs32` by `2^n`. -/
private theorem wordAbs32_shift (a n : ℕ) : wordAbs32 (a + n * 2 ^ 23) = wordAbs32 a * 2 ^ (n : ℤ) := by
  unfold wordAbs32
  have e1 : (a + n * 2 ^ 23) % 2 ^ 23 = a % 2 ^ 23 := by omega
  have e2 : (a + n * 2 ^ 23) / 2 ^ 23 = a / 2 ^ 23 + n := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; push_cast; ring

/-- `wordAbs32` increases with the word, from `2^23` up. -/
theorem wordAbs32_le {a c : ℕ} (h : a ≤ c) : wordAbs32 a ≤ wordAbs32 c := by
  unfold wordAbs32
  rcases Nat.lt_or_ge (a / 2 ^ 23) (c / 2 ^ 23) with he | he
  · -- a higher exponent field
    have h1 : ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
      have : a % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
      exact_mod_cast (show 2 ^ 23 + a % 2 ^ 23 < 2 ^ 24 by omega)
    have h2 : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + c % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ^ 23 ≤ 2 ^ 23 + c % 2 ^ 23 by omega)
    have h3 : (2 : ℝ) ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) * 2 ≤ 2 ^ (((c / 2 ^ 23 : ℕ) : ℤ) - 150) := by
      rw [← zpow_add_one₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp : (0 : ℝ) < 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := zpow_pos (by norm_num) _
    calc ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150)
        ≤ 2 ^ 24 * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) := mul_le_mul_of_nonneg_right h1.le hp.le
      _ = 2 ^ 23 * (2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) * 2) := by ring
      _ ≤ ((2 ^ 23 + c % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((c / 2 ^ 23 : ℕ) : ℤ) - 150) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
  · have he' : a / 2 ^ 23 = c / 2 ^ 23 := le_antisymm (Nat.div_le_div_right h) he
    rw [he']
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (show 2 ^ 23 + a % 2 ^ 23 ≤ 2 ^ 23 + c % 2 ^ 23 by omega)

/-- **The word arithmetic of the reduction.** -/
private theorem lq32_bits (ix : ℕ) (h2 : ix < 0x7f800000) :
    ((BitVec.ofNat 32 ix + wAdd32) >>> 23).toNat = (ix + 0xcc8000) / 2 ^ 23 ∧
      ((BitVec.ofNat 32 ix + wAdd32) >>> 16).toNat % 128 = (ix + 0xcc8000) % 2 ^ 23 / 2 ^ 16 ∧
      (BitVec.ofNat 32 ix - (((BitVec.ofNat 32 ix + wAdd32) >>> 23) <<< 23) + 0x40000000#32).toNat =
        (ix + 0xcc8000) % 2 ^ 23 + wOff32 := by
  have hu : (BitVec.ofNat 32 ix + wAdd32).toNat = ix + 0xcc8000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wAdd32.toNat = 0xcc8000 from rfl]; omega
  have hk : ((BitVec.ofNat 32 ix + wAdd32) >>> 23).toNat = (ix + 0xcc8000) / 2 ^ 23 := by
    rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
  refine ⟨hk, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, hk, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, show (0x40000000#32).toNat = 1073741824 from rfl]
    unfold wOff32
    have : (ix + 0xcc8000) / 2 ^ 23 * 2 ^ 23 + (ix + 0xcc8000) % 2 ^ 23 = ix + 0xcc8000 :=
      Nat.div_add_mod' _ _
    have hq : (ix + 0xcc8000) / 2 ^ 23 < 257 := by omega
    have e1 : (ix + 0xcc8000) / 2 ^ 23 * 2 ^ 23 % 2 ^ 32 = (ix + 0xcc8000) / 2 ^ 23 * 2 ^ 23 :=
      Nat.mod_eq_of_lt (by omega)
    have e2 : ix % 2 ^ 32 = ix := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    omega

/-- **The reduction**, on the word of a positive normal binary32. -/
theorem lq32_red_word (ix : ℕ) (h1 : 2 ^ 23 ≤ ix) (h2 : ix < 0x7f800000) :
    ∃ q j zw : ℕ, 2 ≤ q ∧ q ≤ 256 ∧ j < 128 ∧ wOff32 + j * 2 ^ 16 ≤ zw ∧
      zw < wOff32 + (j + 1) * 2 ^ 16 ∧
      ((BitVec.ofNat 32 ix + wAdd32) >>> 23).toNat = q ∧
      ((BitVec.ofNat 32 ix + wAdd32) >>> 16).toNat % 128 = j ∧
      (BitVec.ofNat 32 ix - (((BitVec.ofNat 32 ix + wAdd32) >>> 23) <<< 23) + 0x40000000#32).toNat =
        zw ∧
      wordAbs32 zw * 2 ^ ((q : ℤ) - 128) = wordAbs32 ix := by
  obtain ⟨hk, hj, hz⟩ := lq32_bits _ h2
  generalize hq : (ix + 0xcc8000) / 2 ^ 23 = q at hk
  generalize hrem : (ix + 0xcc8000) % 2 ^ 23 = rem at hj hz
  have hqr : q * 2 ^ 23 + rem = ix + 0xcc8000 := by
    rw [← hq, ← hrem]; exact Nat.div_add_mod' _ _
  have hr23 : rem < 2 ^ 23 := by rw [← hrem]; exact Nat.mod_lt _ (by norm_num)
  have hoff : wOff32 = 1060339712 := rfl
  refine ⟨q, rem / 2 ^ 16, rem + wOff32, by omega, by omega, by omega, by omega, by omega, hk, hj,
    hz, ?_⟩
  by_cases hq3 : 128 ≤ q
  · have hix : ix = (rem + wOff32) + (q - 128) * 2 ^ 23 := by omega
    rw [hix, wordAbs32_shift, Nat.cast_sub hq3]; push_cast; rfl
  · have hix : rem + wOff32 = ix + (128 - q) * 2 ^ 23 := by omega
    rw [hix, wordAbs32_shift, Nat.cast_sub (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
    push_cast
    rw [show (128 : ℤ) - q + (q - 128) = 0 by ring, zpow_zero, mul_one]

set_option maxRecDepth 8000 in
/-- A positive normal binary32 word is finite, of value `wordAbs32`. -/
theorem f32_word {a : ℕ} (h1 : 2 ^ 23 ≤ a) (h2 : a < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits a : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits a : Binary32) = wordAbs32 a := by
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits a : Binary32) = a :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 32; omega)
  have hf : Fin32 (ExecFloat.Binary.ofNatBits a : Binary32) := (fin_iff_word _).2 (by rw [hw]; omega)
  refine ⟨hf, ?_⟩
  rw [val_of_word _ hf (by rw [hw]; omega), hw, wordAbs32]
  have e1 : a / 2 ^ 31 = 0 := by omega
  have e2 : a / 2 ^ 23 % 256 = a / 2 ^ 23 := by omega
  simp only [e1, e2, zero_ne_one, ↓reduceIte, one_mul]

/-- A binary32 `x` with a positive normal word is finite, of value `wordAbs32` of its word. -/
theorem f32_self {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 x ∧ val x = wordAbs32 (ExecFloat.Binary.toNatBits x) := by
  have hf : Fin32 x := (fin_iff_word _).2 (by omega)
  refine ⟨hf, ?_⟩
  rw [val_of_word _ hf (by omega), wordAbs32]
  have e1 : ExecFloat.Binary.toNatBits x / 2 ^ 31 = 0 := by omega
  have e2 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = ExecFloat.Binary.toNatBits x / 2 ^ 23 := by
    omega
  simp only [e1, e2, zero_ne_one, ↓reduceIte, one_mul]

end Mathri.Log2
