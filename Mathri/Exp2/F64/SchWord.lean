/-
Schraudolph's trick in binary64 (`Mathri.Real.sch_ratio_gen`): from `s = 1.5·2^52 + k`,
`|k| ≤ 66900000` (a binary64 sum), the result word

    ((bits(s) << 36) + 0x3fef500000000000) mod 2^64 = k·2^36 + 0x3fef500000000000

read as a binary64 is within `1/16` of `2^z` for every `z` with `|k/2^16 - z| ≤ 1/128`: the word is
`2^52·(1023 - 11/256 + k/2^16)`, whose integer part is the exponent and whose fraction `φ` stands for
`2^φ` as `1 + φ`.

The shift keeps the low 28 bits of the word of `s`, which are those of `k` (`2^51 + k` below `2^52`).
-/
module

public import Mathri.F64.Ops
public import Mathri.Real.Schraudolph
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `0x3fef500000000000 = 1023·2^52 - 11·2^44`. -/
def wSchC64 : BitVec 64 := 0x3fef500000000000#64

/-- The result of Schraudolph's trick from `s = 1.5·2^52 + k`:
`ofBits((bits(s) << 36) + 0x3fef500000000000)`. -/
def e2sWord64 (s : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) <<< 36) + wSchC64).toNat)

private theorem sch_word64 (b : ℕ) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 b <<< 36) + wSchC64).toNat =
      (b * 2 ^ 36 % 2 ^ 64 + 4606988904753528832) % 2 ^ 64 := by
  have hC : wSchC64.toNat = 4606988904753528832 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, hC,
    Nat.shiftLeft_eq]

/-- The value of a normal word `E·2^52 + F`, in the form of the chord. -/
private theorem word_val_form64 (E F : ℕ) :
    ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) =
      (2 : ℝ) ^ ((E : ℤ) - 1023) * (1 + ((F : ℤ) : ℝ) / 2 ^ 52) := by
  rw [show (E : ℤ) - 1075 = ((E : ℤ) - 1023) + (-52 : ℤ) by ring, zpow_add₀ (by norm_num)]
  push_cast
  rw [zpow_neg]
  field_simp
  ring

/-- **Schraudolph's word**: within `1/16` (relatively) of `2^z` for `|k/2^16 - z| ≤ 1/128`. -/
theorem e2sWord64_spec {s : Binary64} {k : ℤ} (hk : |k| ≤ 66900000)
    (hb : (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {z : ℝ} (hz : |(k : ℝ) / 65536 - z| ≤ 1 / 128) :
    Fin64 (e2sWord64 s) ∧ |val (e2sWord64 s) - (2 : ℝ) ^ z| ≤ 1 / 16 * (2 : ℝ) ^ z := by
  have hk' := abs_le.1 hk
  have hlt : ExecFloat.Binary.toNatBits s < 2 ^ 64 := toNatBits_lt64 s
  -- the word
  obtain ⟨W, hW, hWe⟩ : ∃ W : ℕ, (W : ℤ) = k * 2 ^ 36 + 4606988904753528832 ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) <<< 36) + wSchC64).toNat = W := by
    rw [sch_word64 _ hlt]
    generalize ExecFloat.Binary.toNatBits s = b at hb hlt
    exact ⟨(k * 2 ^ 36 + 4606988904753528832).toNat, by omega, by omega⟩
  have hE1 : 0 < W / 2 ^ 52 := by omega
  have hE2 : W / 2 ^ 52 < 2047 := by omega
  have hF : W % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hWw : W = (if false = true then 2 ^ 63 else 0) + W / 2 ^ 52 * 2 ^ 52 + W % 2 ^ 52 := by
    simp only [Bool.false_eq_true, ite_false]; omega
  obtain ⟨hfin, hval⟩ := val_ofNatBits_normal false (W / 2 ^ 52) (W % 2 ^ 52) hE1 hE2 hF
  rw [← hWw] at hfin hval
  unfold e2sWord64
  rw [hWe]
  refine ⟨hfin, ?_⟩
  rw [hval]
  simp only [Bool.false_eq_true, ite_false, one_mul]
  have hF0 : (0 : ℤ) ≤ ((W % 2 ^ 52 : ℕ) : ℤ) := by positivity
  have hF1 : ((W % 2 ^ 52 : ℕ) : ℤ) < 2 ^ 52 := by exact_mod_cast hF
  have hrel : (k : ℝ) / 65536 - 11 / 256 =
      ((((W / 2 ^ 52 : ℕ) : ℤ) : ℝ) - 1023) + ((((W % 2 ^ 52 : ℕ) : ℤ) : ℝ)) / 2 ^ 52 := by
    have h2 : ((W / 2 ^ 52 : ℕ) : ℝ) * 2 ^ 52 + ((W % 2 ^ 52 : ℕ) : ℝ) =
        (k : ℝ) * 2 ^ 36 + 4606988904753528832 := by
      have h1 : ((W : ℕ) : ℝ) = k * 2 ^ 36 + 4606988904753528832 := by exact_mod_cast hW
      rw [← h1]; exact_mod_cast (Nat.div_add_mod' W (2 ^ 52))
    have key : (((W % 2 ^ 52 : ℕ) : ℝ)) / 2 ^ 52 =
        ((k : ℝ) * 2 ^ 36 + 4606988904753528832 - ((W / 2 ^ 52 : ℕ) : ℝ) * 2 ^ 52) / 2 ^ 52 := by
      rw [← h2]; ring
    rw [Int.cast_natCast, Int.cast_natCast, key]
    ring
  have hφ0 : (0 : ℝ) ≤ (((W % 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 52 := by positivity
  have hφ1 : (((W % 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 52 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (((W % 2 ^ 52 : ℕ) : ℤ) : ℝ) < 2 ^ 52 := by exact_mod_cast hF1
    linarith only [this]
  have hr := Mathri.Real.sch_ratio_gen (e := ((W / 2 ^ 52 : ℕ) : ℤ) - 1023) (w := (k : ℝ) / 65536) hφ0 hφ1
    (by push_cast; rw [hrel]; push_cast; ring) hz
  rw [word_val_form64]
  simpa only [Int.cast_natCast] using hr

end Mathri.Exp2
