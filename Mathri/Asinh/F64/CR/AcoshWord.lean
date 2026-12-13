/-
`W` and `V` of the accurate path of the binary64 `acosh_cr` on the word of `x` (`acCRV_word`): for a
finite `x ≥ 1 + 2^-52`, `2^320 ≤ W < 2^380`, `2^376 + 2^350 ≤ V < 2^381` and `log2 (V/2^376) + 2·ea`
is within `2^-144·log2 u` of `log2 u`, `u = (x + √(x² - 1))²`.
-/
module

public import Mathri.Asinh.F64.CR.AcoshAcc
public import Mathri.Asinh.F64.CR.AcoshSqrt
import Mathri.Asinh.F64.CR.AcoshVLog
import Mathri.Asinh.F64.CR.AccWord
import Mathri.Atan.F64.CR.AccSpecWord

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `x ≥ 1` puts the exponent field at `1023` or above. -/
theorem acCRE_ge {x : Binary64} (hx : Fin64 x) (h1 : 1 ≤ val x) :
    1023 ≤ arcE (ExecFloat.Binary.toNatBits x) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hlo : 1 / 2 ^ 55 ≤ |val x| := by rw [abs_of_nonneg (by linarith only [h1])]; linarith only [h1]
  obtain ⟨-, -, -, hxa, -, -⟩ := arc_word hx hlo
  rw [← hw] at hxa
  by_contra h
  have hM2 : arcM w < 2 ^ 53 := by
    unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  have h1' : |val x| < 2 ^ 53 * 2 ^ ((arcE w : ℤ) - 1075) := by
    rw [hxa]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hM2) (by positivity)
  have h2 : (2 : ℝ) ^ 53 * 2 ^ ((arcE w : ℤ) - 1075) ≤ 2 ^ (0 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    have hb : (arcE w : ℤ) ≤ 1022 := by exact_mod_cast (show arcE w ≤ 1022 by omega)
    exact zpow_le_zpow_right₀ (by norm_num) (by
      generalize ((arcE w : ℕ) : ℤ) = E at hb ⊢; push_cast; linarith only [hb])
  rw [zpow_zero] at h2
  rw [abs_of_nonneg (by linarith only [h1])] at h1'
  linarith only [h1', h2, h1]

/-- `P2 ≤ 2^374` from `ea ≥ 1`. -/
private theorem acCRP2_le {w : ℕ} (h : asEa w ≠ 0) : asP2 w ≤ 2 ^ 374 := by
  unfold asP2
  split_ifs
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · positivity

/-- **`W` and `V` on the word of `x`**. -/
theorem acCRV_word {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64} (hx : Fin64 x)
    (h1 : 1 + 1 / 2 ^ 52 ≤ val x) :
    2 ^ 320 ≤ acCRW (ExecFloat.Binary.toNatBits x) ∧ acCRW (ExecFloat.Binary.toNatBits x) < 2 ^ 380 ∧
      2 ^ 376 + 2 ^ 350 ≤ acCRV DA (ExecFloat.Binary.toNatBits x) ∧
      acCRV DA (ExecFloat.Binary.toNatBits x) < 2 ^ 381 ∧
      |Real.logb 2 ((acCRV DA (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 376) +
          2 * (asEa (ExecFloat.Binary.toNatBits x) : ℝ) -
          Real.logb 2 ((val x + √(val x ^ 2 - 1)) ^ 2)| ≤
        Real.logb 2 ((val x + √(val x ^ 2 - 1)) ^ 2) / 2 ^ 144 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hx1 : 1 ≤ val x := by linarith only [h1]
  have hxa0 : |val x| = val x := abs_of_nonneg (by linarith only [hx1])
  obtain ⟨-, -, -, hxa, -, -⟩ := arc_word hx (by rw [hxa0]; linarith only [hx1])
  rw [← hw, hxa0] at hxa
  have hE1 : 1023 ≤ arcE w := acCRE_ge hx hx1
  obtain ⟨hA0, hA1, hA2, hAe⟩ := asA_facts w (by omega)
  obtain ⟨hP, hP1, hP0⟩ := asP2_facts w
  set A := asA w with hAd
  set P2 := asP2 w with hP2d
  set ea := asEa w with head
  have ha : val x * 2 ^ 188 = A * (2 : ℝ) ^ ea := by rw [hAe, hxa]
  -- `A ≥ 2^188`, and `A ≥ 2^188 + 2^136` at `ea = 0`
  have hlowR : (ea = 0 ∧ (2 : ℝ) ^ 188 + 2 ^ 136 ≤ A) ∨ ea ≠ 0 := by
    rcases Nat.eq_zero_or_pos ea with h | h
    · left; refine ⟨h, ?_⟩
      rw [h, pow_zero, mul_one] at ha
      rw [← ha]; nlinarith only [h1]
    · right; omega
  have hA188 : 2 ^ 188 ≤ A := by
    rcases hlowR with ⟨-, h⟩ | h
    · have : ((2 ^ 188 : ℕ) : ℝ) ≤ A := by push_cast; linarith only [h]
      exact_mod_cast this
    · exact hA2 h
  have hAA : 2 ^ 376 ≤ A * A := by
    have := Nat.mul_le_mul hA188 hA188; rw [← pow_add] at this; exact this
  have hPA : P2 ≤ A * A := le_trans hP1 hAA
  -- `W`
  have hW0 : 2 ^ 320 ≤ A * A - P2 := by
    rcases hlowR with ⟨h, hA'⟩ | h
    · have hA'' : 2 ^ 188 + 2 ^ 136 ≤ A := by
        have : (((2 ^ 188 + 2 ^ 136 : ℕ)) : ℝ) ≤ A := by push_cast; linarith only [hA']
        exact_mod_cast this
      have := Nat.mul_le_mul hA'' hA''
      have e : (2 ^ 188 + 2 ^ 136) * (2 ^ 188 + 2 ^ 136) = 2 ^ 376 + 2 ^ 325 + 2 ^ 272 := by norm_num
      rw [hP0 h]; omega
    · have := acCRP2_le h; omega
  have hW1 : A * A - P2 < 2 ^ 380 := by
    have := Nat.mul_lt_mul'' hA1 hA1; rw [← pow_add] at this; omega
  have hWd : acCRW w = A * A - P2 := rfl
  have hS := acCRSqrt_spec hDA hW0 hW1
  set S := asSqrt DA (A * A - P2) with hSd
  have hWR : ((A * A - P2 : ℕ) : ℝ) = (A : ℝ) * A - P2 := by
    rw [Nat.cast_sub hPA]; push_cast; ring
  rw [hWR] at hS
  have hPV : P2 ≤ 2 * A * (A + S) := by
    calc P2 ≤ A * A := hPA
      _ ≤ 2 * A * (A + S) := by nlinarith only
  have hV : (acCRV DA w : ℝ) = 2 * A * (A + S) - P2 := by
    have : acCRV DA w = 2 * A * (A + S) - P2 := rfl
    rw [this, Nat.cast_sub hPV]; push_cast; ring
  have hA0' : (2 : ℝ) ^ 188 ≤ A := by exact_mod_cast hA188
  obtain ⟨r1, r2⟩ := acCRV_range hA0' (by exact_mod_cast hA1) (Nat.cast_nonneg _) (by
      rcases hlowR with ⟨h, hA'⟩ | h
      · left; exact ⟨by rw [hP0 h]; norm_num, hA'⟩
      · right; exact_mod_cast acCRP2_le h) hS
  rw [← hV] at r1 r2
  refine ⟨by rw [hWd]; exact hW0, by rw [hWd]; exact hW1, by exact_mod_cast r1, by exact_mod_cast r2, ?_⟩
  have hl := acCRV_log (le_trans (by norm_num) hA0') (by positivity : (0 : ℝ) < 2 ^ ea) hx1 ha hP hS
  rw [← hV] at hl
  have e : Real.logb 2 (((2 : ℝ) ^ ea) ^ 2) = 2 * (ea : ℝ) := by
    rw [← pow_mul, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  rw [e] at hl
  exact hl

end Mathri.Asinh
