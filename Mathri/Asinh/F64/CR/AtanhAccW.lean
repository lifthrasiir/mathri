/-
`V` of the accurate path of the binary64 `atanh_cr` on the word `w` of `x` (`atCRV_facts`): for
`996 ≤ E ≤ 1022` (`2^-27 ≤ |x| < 1`), `2^376 + 2^350 ≤ V < 2^381`, `K ≤ 51`, and
`log2 (V/2^376) + K` is within `2^-142·log2 u` of `log2 u`, `u = (1 + a)/(1 - a)`, `a = M·2^(E - 1075)`.

`N = 2M·2^(376 - K)` against `d` (`atCR_N_facts`): `2^52·d < 2M·2^⌊log2 d⌋ < 2^54·d`, and below
`t = 138` (`K = 0`) `d·(2^27 + 1) ≤ 2^54·M` from `a ≥ 2^-27`.
-/
module

import Mathri.Asinh.F64.CR.AtanhAccV
public import Mathri.Asinh.F64.CR.AtanhAcc
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Atan.F64.CR.AccThetaRec

@[expose] public section

namespace Mathri.Asinh

open Mathri.Atan

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **`N = 2M·2^(376 - K)` against `d`**. -/
private theorem atCR_N_facts {w : ℕ} (hE0 : 996 ≤ arcE w) (hE1 : arcE w ≤ 1022) :
    2 * arcM w * 2 ^ (376 - atCRK w) < 2 ^ 379 * atCRd w ∧
      (atCRK w = 0 → 2 ^ 323 * (2 ^ 27 + 1) * atCRd w ≤ 2 * arcM w * 2 ^ (376 - atCRK w)) ∧
      (atCRK w ≠ 0 → 2 ^ 377 * atCRd w ≤ 2 * arcM w * 2 ^ (376 - atCRK w)) := by
  obtain ⟨hd1, hdM, hsM, hl1, hl2, hl78, ht1, ht2, hlt, -, -⟩ := atCR_d_facts hE0 hE1
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hM2 : arcM w < 2 ^ 53 := by
    unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  set d := atCRd w
  set M := arcM w
  set l := Nat.log2 d
  set t := atCRt w
  have hK : atCRK w = t - 138 := rfl
  have hA : 2 ^ 52 * d < 2 * M * 2 ^ l := by
    calc 2 ^ 52 * d < 2 ^ 52 * 2 ^ (l + 1) := Nat.mul_lt_mul_of_pos_left hl2 (by positivity)
      _ = 2 ^ 53 * 2 ^ l := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 * M * 2 ^ l := Nat.mul_le_mul_right _ (by omega)
  have hB : 2 * M * 2 ^ l < 2 ^ 54 * d := by
    calc 2 * M * 2 ^ l < 2 ^ 54 * 2 ^ l := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2 ^ 54 * d := Nat.mul_le_mul_left _ hl1
  by_cases h0 : atCRK w = 0
  · rw [h0, Nat.sub_zero]
    have hl51 : 51 ≤ l := by omega
    have e1 : 2 ^ 376 = 2 ^ l * 2 ^ (376 - l) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (376 - l) ≤ 2 ^ 325 := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨?_, fun _ => ?_, fun h => absurd rfl h⟩
    · calc 2 * M * 2 ^ 376 = 2 * M * 2 ^ l * 2 ^ (376 - l) := by rw [e1]; ring
        _ < 2 ^ 54 * d * 2 ^ (376 - l) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
        _ ≤ 2 ^ 54 * d * 2 ^ 325 := Nat.mul_le_mul_left _ e2
        _ = 2 ^ 379 * d := by ring
    · set X := 2 ^ (1075 - arcE w)
      have h27 : X * 2 ^ 27 ≤ M * 2 ^ 54 :=
        calc X * 2 ^ 27 ≤ M * 2 ^ 27 * 2 ^ 27 := Nat.mul_le_mul_right _ hsM
          _ = M * 2 ^ 54 := by ring
      have h1 : d * 2 ^ 27 + M * 2 ^ 27 ≤ M * 2 ^ 54 := by rw [← Nat.add_mul, hdM]; exact h27
      have h2 : d ≤ M * 2 ^ 27 := le_trans (by omega) hsM
      have hk : d * (2 ^ 27 + 1) ≤ 2 ^ 54 * M := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ 54) M]; linarith only [h1, h2]
      calc 2 ^ 323 * (2 ^ 27 + 1) * d = 2 ^ 323 * (d * (2 ^ 27 + 1)) := by ring
        _ ≤ 2 ^ 323 * (2 ^ 54 * M) := Nat.mul_le_mul_left _ hk
        _ = 2 * M * 2 ^ 376 := by ring
  · have e1 : 2 ^ (376 - atCRK w) = 2 ^ l * 2 ^ 325 := by rw [← pow_add]; congr 1; omega
    rw [e1]
    refine ⟨?_, fun h => absurd h h0, fun _ => ?_⟩
    · calc 2 * M * (2 ^ l * 2 ^ 325) = 2 * M * 2 ^ l * 2 ^ 325 := by ring
        _ < 2 ^ 54 * d * 2 ^ 325 := Nat.mul_lt_mul_of_pos_right hB (by positivity)
        _ = 2 ^ 379 * d := by ring
    · calc 2 ^ 377 * d = 2 ^ 52 * d * 2 ^ 325 := by ring
        _ ≤ 2 * M * 2 ^ l * 2 ^ 325 := Nat.mul_le_mul_right _ hA.le
        _ = 2 * M * (2 ^ l * 2 ^ 325) := by ring

/-- `(1 + a)/(1 - a) = 1 + 2M/d` for `a = M·2^(E - 1075)`. -/
private theorem atCR_u_eq {w : ℕ} (hE0 : 996 ≤ arcE w) (hE1 : arcE w ≤ 1022) :
    (1 + (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075)) / (1 - (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075)) =
      1 + 2 * (arcM w : ℝ) / atCRd w := by
  obtain ⟨hd1, hdM, -⟩ := atCR_d_facts hE0 hE1
  have hz : ((arcE w : ℤ) - 1075) = -((1075 - arcE w : ℕ) : ℤ) := by push_cast [show arcE w ≤ 1075 by omega]; ring
  have hX : ((2 : ℝ) ^ (1075 - arcE w)) = atCRd w + arcM w := by exact_mod_cast hdM.symm
  have hd0 : (0 : ℝ) < atCRd w := by exact_mod_cast hd1
  rw [hz, zpow_neg, zpow_natCast, hX]
  have hM0 : (0 : ℝ) ≤ arcM w := Nat.cast_nonneg _
  generalize ((arcM w : ℕ) : ℝ) = M at *
  generalize ((atCRd w : ℕ) : ℝ) = d at *
  have hX0 : 0 < d + M := by linarith only [hd0, hM0]
  have e1 : 1 + M * (d + M)⁻¹ = (d + 2 * M) / (d + M) := by field_simp; ring
  have e2 : 1 - M * (d + M)⁻¹ = d / (d + M) := by field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ hX0.ne']
  field_simp

/-- **`V` on the word of `x`**. -/
theorem atCRV_facts {DA : ArcAccData} (hDA : ArcAccInst DA) {w : ℕ} (hE0 : 996 ≤ arcE w)
    (hE1 : arcE w ≤ 1022) :
    2 ^ 376 + 2 ^ 350 ≤ atCRV DA w ∧ atCRV DA w < 2 ^ 381 ∧ atCRK w ≤ 51 ∧
      |Real.logb 2 ((atCRV DA w : ℝ) / 2 ^ 376) + (atCRK w : ℝ) -
          Real.logb 2 ((1 + (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075)) /
            (1 - (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075)))| ≤
        Real.logb 2 ((1 + (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075)) /
          (1 - (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075))) / 2 ^ 142 := by
  obtain ⟨hd1, -, -, -, -, -, ht1, ht2, -, hD1, hD2⟩ := atCR_d_facts hE0 hE1
  obtain ⟨hN1, hN2, hN3⟩ := atCR_N_facts hE0 hE1
  rw [atCR_u_eq hE0 hE1]
  have hK51 : atCRK w ≤ 51 := by unfold atCRK; omega
  have hR := rec_iter hDA (by omega : 2 ^ 188 ≤ atCRDd w) hD2
  have hDd : atCRDd w = atCRd w * 2 ^ atCRt w := rfl
  rw [← atCRR, hDd] at hR
  set e := (atCRR DA w : ℝ) * ((atCRd w * 2 ^ atCRt w : ℕ) : ℝ) / ((2 : ℝ) ^ 190) ^ 2 - 1 with hed
  have hm : (min (atCRt w) 138 - 3) + 380 = 376 - atCRK w + 1 + atCRt w := by unfold atCRK; omega
  have hV := atCR_V_eq (M := arcM w) (R := atCRR DA w) (by omega : 0 < atCRd w) hm
  rw [← hed] at hV
  have hVd : atCRV DA w = 2 ^ (376 - atCRK w) + arcM w * atCRR DA w * 2 ^ (min (atCRt w) 138 - 3) :=
    rfl
  rw [← hVd] at hV
  set d := atCRd w
  set K := atCRK w
  set N := 2 * arcM w * 2 ^ (376 - K) with hNd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set P : ℝ := 2 ^ (376 - K) with hPd
  have hP0 : 0 < P := by positivity
  have hPK : P * 2 ^ K = 2 ^ 376 := by rw [hPd, ← pow_add]; congr 1; omega
  have hP1 : P ≤ 2 ^ 376 := by
    rw [hPd]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  -- the range
  have hQ1 : (N : ℝ) / d < 2 ^ 379 := by
    rw [div_lt_iff₀ hd0]; exact_mod_cast hN1
  obtain ⟨r1, r2⟩ := atCR_V_range (P := P) (Q := (N : ℝ) / d) (e := e) hP1 (by positivity) hQ1 (by
    by_cases h0 : K = 0
    · have k : (2 : ℝ) ^ 323 * (2 ^ 27 + 1) ≤ (N : ℝ) / d := by
        rw [le_div_iff₀ hd0]; exact_mod_cast hN2 h0
      have hP : P = 2 ^ 376 := by rw [hPd, h0]
      have k2 : (2 : ℝ) ^ 323 * (2 ^ 27 + 1) * (1 - 1 / 10 ^ 43) ≤ (N : ℝ) / d * (1 - 1 / 10 ^ 43) :=
        mul_le_mul_of_nonneg_right k (by norm_num)
      have k3 : (2 : ℝ) ^ 350 ≤ 2 ^ 323 * (2 ^ 27 + 1) * (1 - 1 / 10 ^ 43) := by norm_num
      linarith only [k2, k3, hP]
    · have k : (2 : ℝ) ^ 377 ≤ (N : ℝ) / d := by
        rw [le_div_iff₀ hd0]; exact_mod_cast hN3 h0
      have k2 : (2 : ℝ) ^ 377 * (1 - 1 / 10 ^ 43) ≤ (N : ℝ) / d * (1 - 1 / 10 ^ 43) :=
        mul_le_mul_of_nonneg_right k (by norm_num)
      have k3 : (2 : ℝ) ^ 376 + 2 ^ 350 ≤ 2 ^ 377 * (1 - 1 / 10 ^ 43) := by norm_num
      linarith only [k2, k3, hP0]) (by rw [hed]; exact hR)
  rw [← hV] at r1 r2
  refine ⟨by exact_mod_cast r1, by exact_mod_cast r2, hK51, ?_⟩
  -- the logarithm
  have hq0 : 0 < 2 * (arcM w : ℝ) / d := by
    have : (0 : ℝ) < arcM w := by
      have : 0 < arcM w := by unfold arcM; positivity
      exact_mod_cast this
    positivity
  have hVq : ((atCRV DA w : ℕ) : ℝ) = P + 2 * (arcM w : ℝ) / d * P * (1 + e) := by
    rw [hV, hNd]; push_cast; ring
  have hl := atCR_V_log hP0 hq0 (by rw [hed]; exact hR) hVq
  have hVP : ((atCRV DA w : ℕ) : ℝ) / 2 ^ 376 = ((atCRV DA w : ℕ) : ℝ) / P / 2 ^ K := by
    rw [← hPK]; field_simp
  have hV0 : (0 : ℝ) < ((atCRV DA w : ℕ) : ℝ) / P := by
    have : (0 : ℝ) < ((atCRV DA w : ℕ) : ℝ) := by
      exact lt_of_lt_of_le (by positivity) r1
    positivity
  rw [hVP, Real.logb_div hV0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  rw [show Real.logb 2 (((atCRV DA w : ℕ) : ℝ) / P) - (K : ℝ) * 1 + (K : ℝ) -
      Real.logb 2 (1 + 2 * (arcM w : ℝ) / d) =
      Real.logb 2 (((atCRV DA w : ℕ) : ℝ) / P) - Real.logb 2 (1 + 2 * (arcM w : ℝ) / d) by ring]
  exact hl

end Mathri.Asinh
