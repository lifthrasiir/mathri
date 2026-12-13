/-
`V` of the accurate path of the binary64 `asinh_cr` on the word of `x` (`asV_word`): for a finite
`x` with `|x| ≥ 2^-26`, `2^376 + 2^350 ≤ V < 2^381` and `log2 (V/2^376) + 2·ea` is within
`2^-144·log2 u` of `log2 u`, `u = (|x| + √(1 + x²))²`.
-/
module

public import Mathri.Asinh.F64.CR.AccSqrt
public import Mathri.Asinh.F64.CR.AccVLog
public import Mathri.Atan.F64.CR.AccSpecWord

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `A = m·2^188`: its range, and `A·2^ea = |x|·2^188`. -/
theorem asA_facts (w : ℕ) (hE1 : 997 ≤ arcE w) :
    2 ^ 162 ≤ asA w ∧ asA w < 2 ^ 189 ∧ (asEa w ≠ 0 → 2 ^ 188 ≤ asA w) ∧
      (asA w : ℝ) * 2 ^ asEa w = (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) * 2 ^ 188 := by
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hM2 : arcM w < 2 ^ 53 := by
    unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  set E := arcE w with hEd
  set M := arcM w with hMd
  have hA : asA w = M * 2 ^ (min E 1023 - 887) := rfl
  have hea : asEa w = E - min E 1023 := rfl
  rw [hA, hea]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 2 ^ 162 = 2 ^ 52 * 2 ^ 110 := by norm_num
      _ ≤ M * 2 ^ (min E 1023 - 887) :=
        Nat.mul_le_mul hM1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · calc M * 2 ^ (min E 1023 - 887) < 2 ^ 53 * 2 ^ 136 :=
          Nat.mul_lt_mul_of_lt_of_le hM2 (Nat.pow_le_pow_right (by norm_num) (by omega))
            (by positivity)
      _ = 2 ^ 189 := by norm_num
  · intro h
    rw [show min E 1023 = 1023 by omega]
    calc 2 ^ 188 = 2 ^ 52 * 2 ^ 136 := by norm_num
      _ ≤ M * 2 ^ (1023 - 887) := Nat.mul_le_mul hM1 le_rfl
  · push_cast
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    congr 1; push_cast [show 887 ≤ min E 1023 by omega, show min E 1023 ≤ E from min_le_left _ _]
    ring

/-- `P2`: `P2·c² = 2^376` up to `ea = 188`, `0` beyond with `c² ≥ 2^378`; `P2 = 2^376` at `ea = 0`. -/
theorem asP2_facts (w : ℕ) :
    ((asP2 w : ℝ) * ((2 : ℝ) ^ asEa w) ^ 2 = 2 ^ 376 ∨
        ((asP2 w : ℝ) = 0 ∧ (2 : ℝ) ^ 378 ≤ ((2 : ℝ) ^ asEa w) ^ 2)) ∧
      asP2 w ≤ 2 ^ 376 ∧ (asEa w = 0 → asP2 w = 2 ^ 376) := by
  unfold asP2
  split_ifs with h
  · refine ⟨Or.inl ?_, Nat.pow_le_pow_right (by norm_num) (by omega), fun h0 => by rw [h0]⟩
    push_cast; rw [← pow_mul, ← pow_add]; congr 1; omega
  · refine ⟨Or.inr ⟨by simp, ?_⟩, by positivity, fun h0 => by omega⟩
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- `|x| ≥ 2^-26` puts the exponent field at `997` or above. -/
theorem asE_ge {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    997 ≤ arcE (ExecFloat.Binary.toNatBits x) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, -, -, hxa, -, -⟩ := arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 26).trans hlo)
  rw [← hw] at hxa
  by_contra h
  have hM2 : arcM w < 2 ^ 53 := by
    unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  have h1 : |val x| < 2 ^ 53 * 2 ^ ((arcE w : ℤ) - 1075) := by
    rw [hxa]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hM2) (by positivity)
  have h2 : (2 : ℝ) ^ 53 * 2 ^ ((arcE w : ℤ) - 1075) ≤ 2 ^ (-26 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    have hb : (arcE w : ℤ) ≤ 996 := by exact_mod_cast (show arcE w ≤ 996 by omega)
    exact zpow_le_zpow_right₀ (by norm_num) (by
      generalize ((arcE w : ℕ) : ℤ) = E at hb ⊢; push_cast; linarith only [hb])
  have h3 : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
  rw [h3] at h2
  linarith only [h1, h2, hlo]

/-- **`V` on the word of `x`**. -/
theorem asV_word {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    2 ^ 376 + 2 ^ 350 ≤ asV DA (ExecFloat.Binary.toNatBits x) ∧
      asV DA (ExecFloat.Binary.toNatBits x) < 2 ^ 381 ∧
      |Real.logb 2 ((asV DA (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 376) +
          2 * (asEa (ExecFloat.Binary.toNatBits x) : ℝ) -
          Real.logb 2 ((|val x| + √(1 + |val x| ^ 2)) ^ 2)| ≤
        Real.logb 2 ((|val x| + √(1 + |val x| ^ 2)) ^ 2) / 2 ^ 144 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, -, -, hxa, -, -⟩ := arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 26).trans hlo)
  rw [← hw] at hxa
  have hE1 : 997 ≤ arcE w := asE_ge hx hlo
  obtain ⟨hA0, hA1, hA2, hAe⟩ := asA_facts w hE1
  obtain ⟨hP, hP1, hP0⟩ := asP2_facts w
  set A := asA w with hAd
  set P2 := asP2 w with hP2d
  set ea := asEa w with head
  -- the square root
  have hW0 : 2 ^ 376 ≤ A * A + P2 := by
    rcases Nat.eq_zero_or_pos ea with h | h
    · rw [hP0 h]; omega
    · have := Nat.mul_le_mul (hA2 h.ne') (hA2 h.ne'); rw [← pow_add] at this; omega
  have hW1 : A * A + P2 < 2 ^ 380 := by
    have := Nat.mul_lt_mul'' hA1 hA1; rw [← pow_add] at this; omega
  have hS := asSqrt_spec hDA (by omega : 2 ^ 327 ≤ A * A + P2) hW1
  set S := asSqrt DA (A * A + P2) with hSd
  have hV : (asV DA w : ℝ) = 2 * A * (A + S) + P2 := by
    unfold asV; rw [← hAd, ← hP2d, ← hSd]; push_cast; ring
  have hS' : |(S : ℝ) - √((A : ℝ) * A + P2)| ≤ √((A : ℝ) * A + P2) / 2 ^ 145 := by
    have e : ((A * A + P2 : ℕ) : ℝ) = (A : ℝ) * A + P2 := by push_cast; ring
    rw [e] at hS; exact hS
  have hA0' : (2 : ℝ) ^ 162 ≤ A := by exact_mod_cast hA0
  obtain ⟨r1, r2⟩ := asV_range hA0' (by exact_mod_cast hA1) (Nat.cast_nonneg _)
    (by exact_mod_cast hP1) (by
      rcases Nat.eq_zero_or_pos ea with h | h
      · left; rw [hP0 h]; norm_num
      · right; exact_mod_cast hA2 h.ne') hS'
  rw [← hV] at r1 r2
  refine ⟨by exact_mod_cast r1, by exact_mod_cast r2, ?_⟩
  have ha : |val x| * 2 ^ 188 = A * (2 : ℝ) ^ ea := by rw [hAe, hxa]
  have hl := asV_log hA0' (by positivity : (0 : ℝ) < 2 ^ ea) ha hP hS'
  rw [← hV] at hl
  have e : Real.logb 2 (((2 : ℝ) ^ ea) ^ 2) = 2 * (ea : ℝ) := by
    rw [← pow_mul, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  rw [e] at hl
  exact hl

end Mathri.Asinh
