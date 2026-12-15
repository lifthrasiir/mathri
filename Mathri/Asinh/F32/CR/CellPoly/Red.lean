/-
The words of the CellPoly logarithm (`Mathri.Asinh.cpLogM`), read off `v = rnd(1 + u)` for
`1 ≤ v < 2^132`: with `k` the exponent of `v` and `j` its next 7 bits,

* `v >> 52 = 1023 + k`, and the table index is `j`;
* `T` (the word of `v` with its low 45 bits cleared) is `2^k·(1 + j/128)`, and
  `T ≤ v < T + 2^k/128`;
* `(2046 - (v >> 52)) << 52` is the word of `2^-k`;
* `kd = cvt(v >> 52) - 1023` is `k`, exactly, in every mode.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Fn
import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The mask `0xffffe00000000000` clears the low 45 bits. -/
private theorem and_maskT (w : ℕ) (hw : w < 2 ^ 64) :
    w &&& 0xffffe00000000000 = w / 2 ^ 45 * 2 ^ 45 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (0xffffe00000000000 : ℕ) = 2 ^ 45 * (2 ^ 19 - 1) by norm_num,
    Nat.mul_comm (w / 2 ^ 45), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h1 : 45 ≤ i
  · by_cases h2 : i < 64
    · simp [h1, show i - 45 < 19 by omega]
    · have : w.testBit i = false := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h1, this, show ¬ i - 45 < 19 by omega]
  · simp [h1]

/-- The word of a binary64 in `[1, 2^132)`: sign `0`, exponent field `1023 + k` with `k ≤ 131`. -/
private theorem cp_word {v : Binary64} (hv : Fin64 v) (h1 : 1 ≤ val v) (h2 : val v < 2 ^ 132) :
    ∃ k : ℕ, k ≤ 131 ∧ ExecFloat.Binary.toNatBits v = (1023 + k) * 2 ^ 52 +
      ExecFloat.Binary.toNatBits v % 2 ^ 52 ∧
      val v = ((2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 52 : ℕ) : ℝ) *
        (2 : ℝ) ^ ((k : ℤ) - 52) := by
  set w := ExecFloat.Binary.toNatBits v with hwd
  have hw : w < 2 ^ 64 := toNatBits_lt64 v
  have hE : w / 2 ^ 52 % 2048 ≠ 0 := by
    intro he
    have hs := val_of_word_sub v he
    rw [← hwd] at hs
    have hf : ((w % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt _ (by norm_num)
    have : |val v| < 1 := by
      rw [hs, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
      have hsg : |(if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
      rw [hsg, one_mul, abs_of_nonneg (by positivity)]
      calc ((w % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) ≤ 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
            mul_le_mul_of_nonneg_right hf.le (two_zpow_pos _).le
        _ < 1 := by norm_num
    rw [abs_lt] at this; linarith only [this.2, h1]
  have hv' := val_of_word v hv hE
  rw [← hwd] at hv'
  have hpos : 0 < ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (((w / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) :=
    by positivity
  have hs : w / 2 ^ 63 ≠ 1 := by
    intro hs; simp only [hs, ↓reduceIte] at hv'; linarith only [hv', hpos, h1]
  simp only [hs, ↓reduceIte, one_mul] at hv'
  have hw63 : w < 2 ^ 63 := by omega
  have hEe : w / 2 ^ 52 % 2048 = w / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  rw [hEe] at hv'
  set E := w / 2 ^ 52 with hEd
  have hF : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    have := Nat.mod_lt w (show 2 ^ 52 > 0 by norm_num); exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53)
  have hF0 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ 52 ≤ 2 ^ 52 + w % 2 ^ 52)
  have hE1 : 1023 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-53 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : val v < 1 := by
      rw [hv']
      calc _ ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ < 2 ^ 53 * 2 ^ (-53 : ℤ) := mul_lt_mul_of_pos_right hF (two_zpow_pos _)
        _ = 1 := by norm_num
    linarith only [this, h1]
  have hE2 : E ≤ 1023 + 131 := by
    by_contra hc
    have : (2 : ℝ) ^ (80 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 132 ≤ val v := by
      rw [hv']
      calc (2 : ℝ) ^ 132 = 2 ^ 52 * 2 ^ (80 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul hF0 this (by positivity) (by positivity)
    linarith only [this, h2]
  have e1 : ((E - 1023 : ℕ) : ℤ) = (E : ℤ) - 1023 := by omega
  refine ⟨E - 1023, by omega, by omega, ?_⟩
  rw [hv', e1, show (E : ℤ) - 1023 - 52 = (E : ℤ) - 1075 by ring]

private theorem cp_val_T (k J : ℕ) :
    (if false then (-1 : ℝ) else 1) * ((2 ^ 52 + J * 2 ^ 45 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((1023 + k : ℕ) : ℤ) - 1075) = 2 ^ k * (1 + J / 128) := by
  rw [show (((1023 + k : ℕ) : ℤ) - 1075) = (k : ℤ) - 52 by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast]
  simp only [Bool.false_eq_true, ite_false, one_mul]
  push_cast
  field_simp
  ring

private theorem cp_val_sc (k : ℕ) (hk : k ≤ 1023) :
    (if false then (-1 : ℝ) else 1) * ((2 ^ 52 + 0 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((1023 - k : ℕ) : ℤ) - 1075) = 1 / 2 ^ k := by
  rw [show (((1023 - k : ℕ) : ℤ) - 1075) = -52 - (k : ℤ) by push_cast [hk]; ring,
    zpow_sub₀ (by norm_num), zpow_natCast]
  simp only [Bool.false_eq_true, ite_false, one_mul]
  push_cast
  field_simp
  norm_num

private theorem cp_val_v (k F J : ℕ) (h1 : J * 2 ^ 45 ≤ F) (h2 : F < (J + 1) * 2 ^ 45) :
    2 ^ k * (1 + (J : ℝ) / 128) ≤ ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 52) ∧
      ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 52) < 2 ^ k * (1 + ((J : ℝ) + 1) / 128) := by
  have e : ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 52) = 2 ^ k * (1 + (F : ℝ) / 2 ^ 52) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; field_simp; norm_num
  have h1' : (J : ℝ) * 2 ^ 45 ≤ F := by exact_mod_cast h1
  have h2' : (F : ℝ) < ((J : ℝ) + 1) * 2 ^ 45 := by exact_mod_cast h2
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [e]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hk.le
    linarith only [h1']
  · apply mul_lt_mul_of_pos_left _ hk
    linarith only [h2']

set_option maxRecDepth 8000 in
/-- **The fields of `v`.** -/
theorem cpBits {v : Binary64} (hv : Fin64 v) (h1 : 1 ≤ val v) (h2 : val v < 2 ^ 132) :
    ∃ k j : ℕ, k ≤ 131 ∧ j < 128 ∧
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) >>> 52).toNat = 1023 + k ∧
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) >>> 45).setWidth 32 &&& 127#32 :
        BitVec 32)).toNat = j ∧
      Fin64 (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& wMaskT).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& wMaskT).toNat : Binary64) =
        2 ^ k * (1 + j / 128) ∧
      Fin64 (ExecFloat.Binary.ofNatBits
        ((2046#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) >>> 52)) <<< 52).toNat :
          Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        ((2046#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) >>> 52)) <<< 52).toNat :
          Binary64) = 1 / 2 ^ k ∧
      2 ^ k * (1 + j / 128) ≤ val v ∧ val v < 2 ^ k * (1 + (j + 1) / 128) := by
  obtain ⟨k, hk, hw, hv'⟩ := cp_word hv h1 h2
  set w := ExecFloat.Binary.toNatBits v with hwd
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 v
  set F := w % 2 ^ 52 with hFd
  have hF : F < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hb : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw64
  have hsh : (BitVec.ofNat 64 w >>> 52).toNat = 1023 + k := by
    rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]; omega
  have eT : (BitVec.ofNat 64 w &&& wMaskT).toNat = (if false then 2 ^ 63 else 0) + (1023 + k) * 2 ^ 52 +
      F / 2 ^ 45 * 2 ^ 45 := by
    rw [BitVec.toNat_and, hb, show wMaskT.toNat = 0xffffe00000000000 from rfl, and_maskT w hw64]
    simp only [Bool.false_eq_true, ite_false]; omega
  have eS : ((2046#64 - (BitVec.ofNat 64 w >>> 52)) <<< 52).toNat =
      (if false then 2 ^ 63 else 0) + (1023 - k) * 2 ^ 52 + 0 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hsh, Nat.shiftLeft_eq,
      show (2046#64).toNat = 2046 from rfl]
    simp only [Bool.false_eq_true, ite_false]; omega
  obtain ⟨fT, vT⟩ := val_ofNatBits_normal false (1023 + k) (F / 2 ^ 45 * 2 ^ 45) (by omega)
    (by omega) (by omega)
  obtain ⟨fS, vS⟩ := val_ofNatBits_normal false (1023 - k) 0 (by omega) (by omega) (by norm_num)
  obtain ⟨b1, b2⟩ := cp_val_v k F (F / 2 ^ 45) (Nat.div_mul_le_self F _) (by omega)
  refine ⟨k, F / 2 ^ 45, hk, by omega, hsh, ?_, by rw [eT]; exact fT,
    by rw [eT, vT, cp_val_T], by rw [eS]; exact fS, by rw [eS, vS, cp_val_sc k (by omega)],
    by rw [hv']; exact b1, by rw [hv']; exact b2⟩
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hb,
    Nat.shiftRight_eq_div_pow, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `kd = cvt(1023 + k) - 1023 = k`, exactly, in every mode. -/
theorem cpKd (m : Mode) {e : BitVec 64} {k : ℕ} (he : e.toNat = 1023 + k) (hk : k ≤ 131) :
    Fin64 (sub64M m (cvt64M m e) (f64w w1023)) ∧ val (sub64M m (cvt64M m e) (f64w w1023)) = k := by
  obtain ⟨cf, cv⟩ := cvt64M_small m (a := e) (by omega)
  obtain ⟨wf, wv⟩ := of_decodes (w := w1023) (q := 1023) (by decide +kernel)
  rw [he] at cv
  have hg : OnGrid (val (cvt64M m e) - val (f64w w1023)) := by
    rw [cv, wv]; push_cast
    simpa using onGrid_int (k : ℤ) (by rw [abs_lt]; constructor <;> omega)
  obtain ⟨f, v⟩ := subM_exact m cf wf (by
    rw [cv, wv]; push_cast
    have : (k : ℝ) ≤ 131 := by exact_mod_cast hk
    rw [show (1023 + (k : ℝ) - 1023) = k by ring, abs_of_nonneg (by positivity)]
    exact this.trans (by norm_num)) hg
  refine ⟨f, ?_⟩
  rw [v, cv, wv]; push_cast; ring

end Mathri.Asinh
