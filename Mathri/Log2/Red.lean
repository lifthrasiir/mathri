/-
The word arithmetic of the `log2` reductions, binary32 and binary64 alike: for the word `ix` of a
normal positive binary64 and `u = ix + (2^62 - OFF)`,

    kk = ⌊u/2^52⌋,  j = ⌊u/2^45⌋ mod 128,  zw = ix - kk·2^52 + 2^62

where `zw` lies in the `j`-th of the 128 runs of `2^45` words from `OFF`, and the binary64 of word
`zw` is that of `ix` times `2^(1024 - kk)` (`l2_red_word`). Everything is read off the words, through
`wordAbs`.

The exact steps that follow: `z` from its word (`f64_word`), `k` from its word (`cvt_small`),
`k + Lh` (`l2_s0`), and `log2 x = k + λ + log2(1 + w)` for `x = 2^k·z`, `1 + w = z·R`
(`l2_decomp`).
-/
module

public import Mathri.F64.Scale
public import Mathri.F64.Cvt
import Mathri.Real.Log2
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

/-- The binary64 word of `1024`, the exponent bias of the reduction. -/
def w1024 : Nat := 0x4090000000000000

set_option exponentiation.threshold 2000

/-- The word of `0.70052…`, the bottom of the range of `z`: the interval of index `76` is centred
on `1`. -/
def wOff : Nat := 0x3fe66aaaaaaaaaab

/-- `2^62 - OFF`: adding it to the word of `x` puts `k + 1024` in the top bits. -/
def wAdd : BitVec 64 := BitVec.ofNat 64 (2 ^ 62 - wOff)

/-- `2^62 - OFF`. -/
private theorem wAdd_toNat : wAdd.toNat = 7201068154180949 := by decide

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
private theorem wordAbs_shift (a n : ℕ) : wordAbs (a + n * 2 ^ 52) = wordAbs a * 2 ^ (n : ℤ) := by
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

/-! ## The exact steps -/

set_option maxRecDepth 8000 in
/-- A positive normal word below `2^62` is finite, of value `wordAbs`. -/
theorem f64_word {a : ℕ} (h1 : 2 ^ 52 ≤ a) (h2 : a < 2 ^ 62) :
    Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits a : Binary64) = wordAbs a := by
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits a : Binary64) = a :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) := (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hw]; omega), hw]
  simp only [show a < 2 ^ 63 by omega, ↓reduceIte, one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8000 in
/-- A word below `2^53` converts exactly. -/
theorem cvt_small {a : BitVec 64} (h : a.toNat < 2 ^ 53) :
    Fin64 (cvt64F a) ∧ val (cvt64F a) = a.toNat := by
  obtain ⟨hf, hv⟩ := cvt64_spec a
  refine ⟨hf, ?_⟩
  rw [hv, BitVec.toInt_eq_toNat_of_lt (by omega)]
  have := onGrid_of_int (a.toNat : ℤ) 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
  rw [zpow_zero, mul_one] at this
  push_cast
  exact roundAt_of_onGrid (by exact_mod_cast this)

/-- `log2 x = k + λ + log2 (1 + w)` for `x = 2^k·z` and `1 + w = z·r`. -/
theorem l2_decomp {X z r w : ℝ} {k : ℤ} (hz : 0 < z) (hr : 0 < r) (hX : z * 2 ^ k = X)
    (hw : w = z * r - 1) :
    Real.logb 2 X = k + -Real.log r / Real.log 2 + Real.logb 2 (1 + w) := by
  rw [← hX, mul_comm, Mathri.Real.logb2_mul_zpow hz, show 1 + w = z * r by rw [hw]; ring,
    Real.logb_mul hz.ne' hr.ne', Mathri.Real.logb2_eq r]
  ring

/-- Near `1`, `x = 2^k·z` with `z ∈ [0.7, 1.41]` has `k = 0`. -/
theorem l2_k0 {X z : ℝ} {k : ℤ} (hX : z * 2 ^ k = X) (h1 : 7 / 10 ≤ z) (h2 : z ≤ 141 / 100)
    (hn : |X - 1| < 1 / 32) : k = 0 := by
  obtain ⟨n1, n2⟩ := abs_lt.1 hn
  by_contra hk
  rcases lt_or_gt_of_ne hk with hk | hk
  · have : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : z * 2 ^ k ≤ z * 2 ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left this (by linarith)
    norm_num at this; linarith
  · have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : z * 2 ^ (1 : ℤ) ≤ z * 2 ^ k := mul_le_mul_of_nonneg_left this (by linarith)
    norm_num at this; linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- `k + Lh`, exact, for an integer `|k| ≤ K` and `Lh` a multiple of `2^-G` with `(K + 0.52)·2^G` below
`2^53`. -/
theorem l2_s0 {A LH : Binary64} {k : ℤ} {lh : ℚ} {nl : ℤ} {K : ℝ} {G : ℕ} (hkf : Fin64 A)
    (hkv : val A = k) (hk : |(k : ℝ)| ≤ K) (hKG : (K + 52 / 100) * 2 ^ G < 2 ^ 53)
    (fLh : Fin64 LH) (vLh : val LH = lh) (hlh : |(lh : ℝ)| ≤ 52 / 100) (hnl : (lh : ℝ) = nl / 2 ^ G) :
    Fin64 (A + LH) ∧ val (A + LH) = k + lh := by
  have hG : (1 : ℝ) ≤ 2 ^ G := one_le_pow₀ (by norm_num)
  have hK53 : K + 52 / 100 < 2 ^ 53 := by nlinarith
  have hs0f : Fin64 (A + LH) := add_fin hkf fLh (by
    rw [hkv, vLh]
    exact (abs_add_le _ _).trans (by linarith [show (2 : ℝ) ^ 53 ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have hs0v : val (A + LH) = k + lh := by
    rw [add_exact hs0f ?_, hkv, vLh]
    rw [hkv, vLh]
    have hGp : (0 : ℝ) < 2 ^ G := by positivity
    have e : (k : ℝ) + lh = ((k * 2 ^ G + nl : ℤ) : ℝ) * 2 ^ (-(G : ℤ)) := by
      rw [hnl]; simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [zpow_neg, zpow_natCast]; field_simp
    rw [e]
    refine onGrid_of_int _ _ ?_ (by
      have : (G : ℤ) ≤ 53 := by
        by_contra hc
        push Not at hc
        have : (2 : ℝ) ^ 54 ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) (by omega)
        have hK0 : 0 ≤ K := (abs_nonneg _).trans hk
        nlinarith
      omega)
    have hn' : |(nl : ℝ)| ≤ 52 / 100 * 2 ^ G := by
      have : (nl : ℝ) = lh * 2 ^ G := by rw [hnl]; field_simp
      rw [this, abs_mul, abs_of_pos hGp]
      exact mul_le_mul_of_nonneg_right hlh hGp.le
    have : |((k * 2 ^ G + nl : ℤ) : ℝ)| < 2 ^ 53 := by
      have e2 : ((k * 2 ^ G + nl : ℤ) : ℝ) = (k : ℝ) * 2 ^ G + nl := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [e2]
      have h1 : |(k : ℝ) * 2 ^ G| ≤ K * 2 ^ G := by
        rw [abs_mul, abs_of_pos hGp]
        exact mul_le_mul_of_nonneg_right hk hGp.le
      have h2 := abs_add_le ((k : ℝ) * 2 ^ G) (nl : ℝ)
      linarith
    exact_mod_cast this
  exact ⟨hs0f, hs0v⟩

end Mathri.Log2
