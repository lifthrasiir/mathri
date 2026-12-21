/-
A strict truncation scaled by a power of two: if `z` truncates `V` strictly, `1/2^8 ≤ V ≤ 4`,
and
`z'` is `z·2^k` (`-1013 ≤ k ≤ 0`, a normal result), `z'` truncates `V·2^k` strictly
(`truncOK_scale`). The big path of the binary64 `erfc_in` computes `erfc x = 2^-K·V` this way.
No axiom.
-/
module

public import Mathri.F64.EndsZ
public import Mathri.F64.Scale
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **A truncation of `V ≥ 2^-8` is at least `2^-9`.** -/
theorem trunc_lower {z : Binary64} {V : ℝ} (h : TruncOK z V) (hV1 : 1 / 2 ^ 8 ≤ V) :
    1 / 2 ^ 9 ≤ val z := by
  obtain ⟨fz, h1, h2, h3, -⟩ := h
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV1
  have hz0 : 0 < val z := by
    by_contra hn
    have : val z * V ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hV0.le
    linarith only [h1, this]
  have hw := of_decodes (w := 0x3f60000000000000) (q := 1 / 2 ^ 9) (by decide +kernel)
  by_contra hlt
  have hlt' : val z < val (ExecFloat.Binary.ofNatBits 0x3f60000000000000 : Binary64) := by
    rw [hw.2]; push_cast; exact not_le.1 hlt
  have := h3 _ hw.1 (by rw [abs_of_pos hz0, abs_of_pos (by rw [hw.2]; norm_num)]; exact hlt')
  rw [abs_of_pos hV0, abs_of_pos (by rw [hw.2]; norm_num), hw.2] at this
  push_cast at this
  linarith only [this, hV1]

set_option maxRecDepth 10000 in
/-- **A strict truncation scaled by `2^k`.** -/
theorem truncOK_scale {z z' : Binary64} {V : ℝ} {k : ℤ} (h : TruncOK z V)
    (hV1 : 1 / 2 ^ 8 ≤ V) (hV2 : V ≤ 4) (hk : k ≤ 0) (hk2 : -1013 ≤ k) (fz' : Fin64 z')
    (hz' : val z' = val z * 2 ^ k) : TruncOK z' (V * 2 ^ k) := by
  have hl := trunc_lower h hV1
  obtain ⟨fz, h1, h2, h3, h4⟩ := h
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV1
  have hz0 : 0 < val z := lt_of_lt_of_le (by norm_num) hl
  have hp : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hp1 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk
  have hq : (1 : ℝ) ≤ 2 ^ (-k) := one_le_zpow₀ (by norm_num) (by omega)
  have hqk : (2 : ℝ) ^ (-k) * 2 ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num)]; simp
  have hlow : (2 : ℝ) ^ (-1022 : ℤ) ≤ val z * 2 ^ k := by
    calc (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 9 * 2 ^ (-1013 : ℤ) := by norm_num
      _ ≤ val z * 2 ^ k := mul_le_mul hl (zpow_le_zpow_right₀ (by norm_num) hk2) (by positivity)
        hz0.le
  have hV' : 0 < V * 2 ^ k := mul_pos hV0 hp
  have h2' : val z < V := by
    rw [abs_of_pos hz0, abs_of_pos hV0] at h2; exact h2
  have hVlow : (2 : ℝ) ^ (-1022 : ℤ) ≤ V * 2 ^ k :=
    hlow.trans (mul_le_mul_of_nonneg_right h2'.le hp.le)
  refine ⟨fz', ?_, ?_, ?_, ?_⟩
  · rw [hz']; exact mul_pos (mul_pos hz0 hp) hV'
  · rw [hz', abs_of_pos (mul_pos hz0 hp), abs_of_pos hV']
    exact mul_lt_mul_of_pos_right h2' hp
  · intro w₀ fw₀ hw₀
    have fw' := abs_fin fw₀
    have hva := val_abs fw₀
    set w' : Binary64 := ExecFloat.Binary.abs w₀ with hwd
    rw [hz', abs_of_pos (mul_pos hz0 hp)] at hw₀
    rw [← hva] at hw₀
    have hw' : val z * 2 ^ k < val w' := hw₀
    have hw'0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w' := hlow.trans hw'.le
    have hwpos : 0 < val w' := lt_of_lt_of_le (two_zpow_pos (-1022 : ℤ)) hw'0
    rw [← hva, abs_of_pos hV']
    by_cases hbig : val w' * 2 ^ (-k) < 2 ^ (1024 : ℤ)
    · obtain ⟨fw, vw⟩ := scale_word fw' (-k) hw'0
        (le_trans hw'0 (le_mul_of_one_le_right hwpos.le hq)) hbig
      have hwq : 0 < val w' * 2 ^ (-k) := mul_pos hwpos (two_zpow_pos _)
      have hlt : |val z| < |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
          (ExecFloat.Binary.toNatBits w') + BitVec.ofInt 64 (-k * 2 ^ 52)).toNat : Binary64)| := by
        rw [vw, abs_of_pos hz0, abs_of_pos hwq]
        have := mul_lt_mul_of_pos_right hw' (two_zpow_pos (-k))
        rwa [mul_assoc, mul_comm (2 ^ k) _, hqk, mul_one] at this
      have := h3 _ fw hlt
      rw [vw, abs_of_pos hV0, abs_of_pos hwq] at this
      have := mul_lt_mul_of_pos_right this hp
      rwa [mul_assoc, hqk, mul_one] at this
    · have h5 := mul_le_mul_of_nonneg_right (not_lt.1 hbig) hp.le
      rw [mul_assoc, hqk, mul_one] at h5
      have h6 := mul_le_mul_of_nonneg_right hV2 hp.le
      have h7 := mul_lt_mul_of_pos_right (show (4 : ℝ) < 2 ^ (1024 : ℤ) by norm_num) hp
      linarith only [h5, h6, h7]
  · intro w' fw' hw'
    have hw0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w' := hw' ▸ hVlow
    obtain ⟨fw, vw⟩ := scale_word fw' (-k) hw0
      (le_trans hw0 (le_mul_of_one_le_right (le_trans (two_zpow_pos (-1022 : ℤ)).le hw0) hq))
      (by
        rw [hw']
        calc V * 2 ^ k * 2 ^ (-k) = V := by rw [mul_assoc, mul_comm (2 ^ k), hqk, mul_one]
          _ < 2 ^ (1024 : ℤ) := by
            have : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_num
            rw [this]; linarith only [hV2, show (4 : ℝ) < 2 ^ 1024 by norm_num])
    refine h4 _ fw ?_
    rw [vw, hw']
    rw [mul_assoc, mul_comm (2 ^ k), hqk, mul_one]

end Mathri.Erfc
