/-
**The tiny branch of the binary64 `atan2pi_p0` is faithful** (`a2pTiny_faith`): on finite
`0 < a ≤ b`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`, `a2pTiny` is within an ulp of `arctan(Q)/π`,
subnormal results and those below the least subnormal included. In units of the last bit of `U`
(`Mathri.Atanpi.fix_core`) the result is within `2^n`, half an ulp, of `U`, and `U` within `1` of
`arctan(Q)/π`; where that lies just below the binade of `U`, `U` is the power of two itself and the
result is `U`.
-/
module

public import Mathri.Atanpi.F64.Atan2Tiny
import Mathri.Atanpi.F64.Atan2TinyFixSpec
import Mathri.Atanpi.F64.Atan2TinyWord
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `t = U >> n` rounded to its half, in units of `U`. -/
private theorem half_near {U n t : ℕ} (htn : t = U / 2 ^ n) :
    |(((t + 1) / 2 : ℕ) : ℝ) * 2 * 2 ^ n - U| ≤ 2 ^ n ∧ (t : ℝ) * 2 ^ n ≤ U := by
  have hp : 0 < 2 ^ n := by positivity
  have hd := Nat.div_add_mod U (2 ^ n)
  have hm := Nat.mod_lt U hp
  rw [← htn, mul_comm] at hd
  obtain ⟨r, hr⟩ : ∃ r, r = (t + 1) / 2 := ⟨_, rfl⟩
  have h1 : t ≤ 2 * r := by omega
  have h2 : 2 * r ≤ t + 1 := by omega
  rw [← hr]
  have g1 : (t : ℝ) ≤ 2 * r := by exact_mod_cast h1
  have g2 : (2 : ℝ) * r ≤ t + 1 := by exact_mod_cast h2
  have g3 : (t : ℝ) * 2 ^ n ≤ U := by exact_mod_cast (by omega : t * 2 ^ n ≤ U)
  have g4 : (U : ℝ) ≤ t * 2 ^ n + 2 ^ n := by exact_mod_cast (by omega : U ≤ t * 2 ^ n + 2 ^ n)
  have hp' : (0 : ℝ) < 2 ^ n := by positivity
  have k1 := mul_le_mul_of_nonneg_right g1 hp'.le
  have k2 := mul_le_mul_of_nonneg_right g2 hp'.le
  exact ⟨by rw [abs_le]; constructor <;> linarith only [k1, k2, g3, g4], g3⟩

/-- **The rounding**, on reals: `r` halves of `t`, `F = Z·σ` with `U` within `1` of `Z`. -/
private theorem faith_real {K t n U : ℕ} {Z σ F : ℝ} (hKt : K = 0 ∨ 2 ^ 53 ≤ t)
    (htn : t = U / 2 ^ n) (hσ : 0 < σ) (hU : |(U : ℝ) - Z| < 1)
    (hF : F = Z * σ) (e : (2 : ℝ) ^ ((K : ℤ) - 1075) = 2 ^ n * σ) :
    |(((t + 1) / 2 : ℕ) : ℝ) * 2 ^ ((K : ℤ) - 1074) - F| ≤ ulp F := by
  obtain ⟨h1, h2⟩ := half_near htn
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have u := abs_lt.1 hU
  have e2 : (2 : ℝ) ^ ((K : ℤ) - 1074) = 2 * (2 ^ n * σ) := by
    rw [← e, show (K : ℤ) - 1074 = 1 + (K - 1075) by ring, zpow_add₀ (by norm_num), zpow_one]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (((t + 1) / 2 : ℕ) : ℝ) * 2 * 2 ^ n := ⟨_, rfl⟩
  rw [← hR] at h1
  have e3 : (((t + 1) / 2 : ℕ) : ℝ) * 2 ^ ((K : ℤ) - 1074) - F = (R - Z) * σ := by
    rw [e2, hF, hR]; ring
  rw [e3, abs_mul, abs_of_pos hσ]
  have hRZ : |R - Z| ≤ 2 ^ n + 1 := (abs_sub_le _ _ _).trans (add_le_add h1 hU.le)
  -- where an ulp of `F` is `2^(K - 1074)`
  have main : (2 : ℝ) ^ ((K : ℤ) - 1074) ≤ ulp F → |R - Z| * σ ≤ ulp F := fun h => by
    have h3 : |R - Z| ≤ 2 * 2 ^ n := by linarith only [hp, hRZ]
    have := mul_le_mul_of_nonneg_right h3 hσ.le
    rw [e2] at h; linarith only [this, h]
  rcases hKt with rfl | hKt
  · exact main (by simpa using ulp64_ge_min F)
  have hKr : (2 : ℝ) ^ 53 ≤ t := by exact_mod_cast hKt
  have hUr : (2 : ℝ) ^ 53 * 2 ^ n ≤ U := (mul_le_mul_of_nonneg_right hKr (by positivity)).trans h2
  have pw : ∀ m : ℕ, (2 : ℝ) ^ ((m : ℤ) + ((K : ℤ) - 1075)) = 2 ^ m * 2 ^ n * σ := fun m => by
    rw [zpow_add₀ (by norm_num), e, zpow_natCast, mul_assoc]
  have hZ0 : 0 < Z := by linarith only [u.2, hUr, hp]
  have hF0 : |F| = Z * σ := by rw [hF, abs_of_pos (mul_pos hZ0 hσ)]
  by_cases hZ : (2 : ℝ) ^ 53 * 2 ^ n ≤ Z
  · refine main ?_
    have := ulp_ge_pow (v := F) (E := (53 : ℕ) + ((K : ℤ) - 1075)) (by
      rw [pw, hF0]; exact mul_le_mul_of_nonneg_right hZ hσ.le)
    rwa [show ((53 : ℕ) : ℤ) + ((K : ℤ) - 1075) - 52 = K - 1074 by push_cast; ring] at this
  · -- `U` is the power of two, and so is the result
    rw [not_le] at hZ
    have hUn : U < 2 ^ 53 * 2 ^ n + 1 := by
      have : (U : ℝ) < 2 ^ 53 * 2 ^ n + 1 := by linarith only [u.2, hZ]
      exact_mod_cast this
    have hUn' : 2 ^ 53 * 2 ^ n ≤ U := by exact_mod_cast hUr
    have hUe : U = 2 ^ 53 * 2 ^ n := by omega
    have ht : t = 2 ^ 53 := by rw [htn, hUe, Nat.mul_div_cancel _ (by positivity)]
    have hRU : R = U := by
      rw [hR, ht, hUe, show (2 ^ 53 + 1) / 2 = 2 ^ 52 by norm_num]; push_cast; ring
    have hb : (2 : ℝ) ^ ((K : ℤ) - 1075) ≤ ulp F := by
      have := ulp_ge_pow (v := F) (E := (52 : ℕ) + ((K : ℤ) - 1075)) (by
        rw [pw, hF0]; exact mul_le_mul_of_nonneg_right (by linarith only [u.2, hUr, hp]) hσ.le)
      rwa [show ((52 : ℕ) : ℤ) + ((K : ℤ) - 1075) - 52 = K - 1075 by push_cast; ring] at this
    rw [hRU]
    have h3 := mul_le_mul_of_nonneg_right hU.le hσ.le
    have h4 := mul_le_mul_of_nonneg_right hp hσ.le
    rw [e] at hb; linarith only [h3, h4, hb]

/-- **The tiny branch is faithful**: on finite `0 < a`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`, within an
ulp of `arctan(Q)/π`. -/
theorem a2pTiny_faith (fm : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55) :
    Fin64 (a2pTiny fm a b) ∧
      |val (a2pTiny fm a b) - Real.arctan (val a / val b) / Real.pi| ≤
        ulp (Real.arctan (val a / val b) / Real.pi) := by
  obtain ⟨K, t, n, U, Z, σ, hK, ht, hK2, ht2, hKt, htn, -, hσ, hU, e2, e1⟩ :=
    fix_core fm (C := 1086#64) (d := 1) (W := a2pFix fm 1086#64 a b) (by norm_num) (by rfl)
      (a2pTiny_norm fa fb ha hb) (div_pos ha ((two_zpow_pos _).trans_le hb)) hQ rfl
  unfold a2pTiny
  rw [A2pFix.rn_word hK ht hK2 ht2]
  obtain ⟨fr, vr⟩ := val_kt (K := K) (t := (t + 1) / 2) (by omega) (by omega) (hKt.imp id (by omega))
  refine ⟨fr, ?_⟩
  rw [vr]
  exact faith_real hKt htn hσ hU e2 (by rw [← e1]; congr 1; push_cast; ring)

end Mathri.Atanpi
