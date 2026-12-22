/-
Schraudolph's trick in binary32 (`Mathri.Real.sch_ratio`): from `t = 1.5·2^23 + N`, `|N| ≤ 32240`
(a binary32 sum), the result word

    ((bits(t) << 15) + 0x3f7a8000) mod 2^32 = N·2^15 + 0x3f7a8000

read as a binary32 is within `1/16` of `2^z` for every `z` with `|N/256 - z| ≤ 1/128`: `N/256` is
`z` rounded to a multiple of `1/256`, and the word is `2^23·(127 - 11/256 + N/256)`, whose integer
part is the exponent and whose fraction `φ` stands for `2^φ` as `1 + φ`. The shift `-11/256`
centres the error of that chord (between `2^-11/256` and `1.07·2^-11/256`).

The words of the shift: `1.5·2^23·2^15 ≡ 0 (mod 2^32)`, so the shift keeps `N·2^15` alone, and
`N·2^15 + 0x3f7a8000` lies between `2^23` and `0x7f800000` for `|N| ≤ 32245`.
-/
module

public import Mathri.Exp2.F32.P1.Red
public import Mathri.Real.Schraudolph
import Mathri.F32.IntWord

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `0x3f7a8000 = 127·2^23 - 11·2^15`. -/
def wSchC : BitVec 32 := 0x3f7a8000#32

/-- The result of Schraudolph's trick from `t = 1.5·2^23 + N`: `ofBits((bits(t) << 15) + 0x3f7a8000)`. -/
def e2sWord (t : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) <<< 15) + wSchC).toNat)

private theorem sch_word (b : ℕ) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 32 b <<< 15) + wSchC).toNat = (b * 2 ^ 15 % 2 ^ 32 + 1064992768) % 2 ^ 32 := by
  have hC : wSchC.toNat = 1064992768 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, hC,
    Nat.shiftLeft_eq]

/-- The value of a normal word `E·2^23 + F`, in the form of the chord. -/
private theorem word_val_form (E F : ℕ) :
    ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150) =
      (2 : ℝ) ^ ((E : ℤ) - 127) * (1 + ((F : ℤ) : ℝ) / 2 ^ 23) := by
  rw [show (E : ℤ) - 150 = ((E : ℤ) - 127) + (-23 : ℤ) by ring, zpow_add₀ (by norm_num)]
  push_cast
  rw [zpow_neg]
  field_simp
  ring

/-- **Schraudolph's word**: within `1/16` (relatively) of `2^z` for `|N/256 - z| ≤ 1/128`. -/
theorem e2sWord_spec {t : Binary32} (ht : Fin32 t) {N : ℤ} (hN : |N| ≤ 32240)
    (hv : val t = 12582912 + N) {z : ℝ} (hz : |(N : ℝ) / 256 - z| ≤ 1 / 128) :
    Fin32 (e2sWord t) ∧ |val (e2sWord t) - (2 : ℝ) ^ z| ≤ 1 / 16 * (2 : ℝ) ^ z := by
  have hN' := abs_le.1 hN
  have hbt := toNatBits_int32 t ht (12582912 + N) (by rw [hv]; push_cast; ring)
    (by linarith only [hN'.1]) (by linarith only [hN'.2])
  have hlt : ExecFloat.Binary.toNatBits t < 2 ^ 32 := (ExecFloat.Binary.toModel t).toNatBits_lt_two_pow
  -- the word
  obtain ⟨W, hW, hWe⟩ : ∃ W : ℕ, (W : ℤ) = N * 2 ^ 15 + 1064992768 ∧
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) <<< 15) + wSchC).toNat = W := by
    rw [sch_word _ hlt]
    generalize ExecFloat.Binary.toNatBits t = b at hbt hlt
    exact ⟨(N * 2 ^ 15 + 1064992768).toNat, by omega, by omega⟩
  have hE1 : 0 < W / 2 ^ 23 := by omega
  have hE2 : W / 2 ^ 23 < 255 := by omega
  have hF : W % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have hWw : W = (if false = true then 2 ^ 31 else 0) + W / 2 ^ 23 * 2 ^ 23 + W % 2 ^ 23 := by
    simp only [Bool.false_eq_true, ite_false]; omega
  obtain ⟨hfin, hval⟩ := val32_ofNatBits_normal false (W / 2 ^ 23) (W % 2 ^ 23) hE1 hE2 hF
  rw [← hWw] at hfin hval
  unfold e2sWord
  rw [hWe]
  refine ⟨hfin, ?_⟩
  rw [hval]
  simp only [Bool.false_eq_true, ite_false, one_mul]
  have hF0 : (0 : ℤ) ≤ ((W % 2 ^ 23 : ℕ) : ℤ) := by positivity
  have hF1 : ((W % 2 ^ 23 : ℕ) : ℤ) < 2 ^ 23 := by exact_mod_cast hF
  have hrel : (N : ℝ) / 256 - 11 / 256 =
      ((((W / 2 ^ 23 : ℕ) : ℤ) : ℝ) - 127) + ((((W % 2 ^ 23 : ℕ) : ℤ) : ℝ)) / 2 ^ 23 := by
    have h2 : ((W / 2 ^ 23 : ℕ) : ℝ) * 2 ^ 23 + ((W % 2 ^ 23 : ℕ) : ℝ) = (N : ℝ) * 2 ^ 15 + 1064992768 := by
      have h1 : ((W : ℕ) : ℝ) = N * 2 ^ 15 + 1064992768 := by exact_mod_cast hW
      rw [← h1]; exact_mod_cast (Nat.div_add_mod' W (2 ^ 23))
    have key : (((W % 2 ^ 23 : ℕ) : ℝ)) / 2 ^ 23 =
        ((N : ℝ) * 2 ^ 15 + 1064992768 - ((W / 2 ^ 23 : ℕ) : ℝ) * 2 ^ 23) / 2 ^ 23 := by
      rw [← h2]; ring
    rw [Int.cast_natCast, Int.cast_natCast, key]
    ring
  have hr := Mathri.Real.sch_ratio hF0 hF1 hrel hz
  rw [word_val_form]
  simpa only [Int.cast_natCast] using hr

end Mathri.Exp2
