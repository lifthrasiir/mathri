/-
The word of a binary32 that holds an integer `n ∈ [2^23, 2^24)`, `0x4b000000 + (n - 2^23)`: the
words of `1.5·2^23 + k`, the rounding trick of the reductions (`Mathri.Exp2.e2pScale` reads `k` off it).
-/
module

public import Mathri.F32.Ops
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000 in
/-- The word of a binary32 that holds an integer `n ∈ [2^23, 2^24)`: `0x4b000000 + (n - 2^23)`. -/
theorem toNatBits_int32 (t : Binary32) (hfin : Fin32 t) (n : ℤ) (ht : val t = n)
    (hlo : 8388608 ≤ n) (hhi : n < 16777216) :
    (ExecFloat.Binary.toNatBits t : ℤ) = 1258291200 + (n - 8388608) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel t = m := ⟨_, rfl⟩
  have hv : m.toReal = n := by rw [← hm]; exact ht
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have hb : ExecFloat.Binary.toNatBits t = m.bits.toNat := by rw [← hm]; rfl
  rw [hb]
  have hn : (8388608 : ℝ) ≤ n := by exact_mod_cast hlo
  have hn' : (n : ℝ) < 16777216 := by exact_mod_cast hhi
  by_cases he : m.expField = 0
  · have := model_abs_toReal_lt_of_expField_eq_zero m he
    rw [hv] at this
    have h1 : (2 : ℝ) ^ (-126 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [abs_of_pos (by linarith only [hn])]; linarith only [hn]
    linarith only [this, h1, h2]
  have hd := model_toReal_normal m hfin' he
  rw [hv] at hd
  have hf := fracField_lt m
  have hs : m.signBit = false := by
    cases hsb : m.signBit
    · rfl
    · rw [hsb] at hd; simp only [ite_true] at hd
      have : (0 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) * 2 ^ ((m.expField : ℤ) - 150) := by
        positivity
      linarith only [this, hd, hn]
  rw [hs] at hd
  simp only [Bool.false_eq_true, ite_false, one_mul] at hd
  have hF : (8388608 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8388608 ≤ 2 ^ 23 + m.fracField)
  have hF' : ((2 ^ 23 + m.fracField : ℕ) : ℝ) < 16777216 := by
    exact_mod_cast (by omega : 2 ^ 23 + m.fracField < 16777216)
  have hE : (m.expField : ℤ) - 150 = 0 := by
    generalize (m.expField : ℤ) - 150 = E at hd
    generalize ((2 ^ 23 + m.fracField : ℕ) : ℝ) = F at hd hF hF'
    rcases lt_trichotomy E 0 with h | h | h
    · have h1 : (2 : ℝ) ^ E ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [hF] : (0 : ℝ) ≤ F)
      linarith only [this, hd, hn, hF']
    · exact h
    · have h1 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [hF] : (0 : ℝ) ≤ F)
      linarith only [this, hd, hn', hF]
  rw [hE, zpow_zero, mul_one] at hd
  have hnf : n = 2 ^ 23 + m.fracField := by exact_mod_cast hd
  obtain ⟨hsw, hEw, hFw⟩ := fields_of_word m
  rw [hs] at hsw
  have hlt : m.bits.toNat < 2 ^ 32 := m.bits.isLt
  have hs31 : m.bits.toNat / 2 ^ 31 ≠ 1 := by
    intro h; rw [h] at hsw; simp at hsw
  have he150 : m.expField = 150 := by omega
  rw [hnf, hFw]
  rw [he150] at hEw
  omega

end Mathri.F32
