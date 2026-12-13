/-
The tiny branch of `atanf` and `asinf` (`|x| < 2^-12`, the word test `ax < 0x39800000`): `x`
itself is within `2^-24·|f(x)|`, so within an ulp, of `arctan x` and of `arcsin x`
(`tiny_atan`, `tiny_asin`): `|x - arctan x| ≤ |x|³/3 + …` and `0 ≤ arcsin x - x ≤ θ³/6` with
`θ = arcsin x`.
-/
module

public import Mathri.Atan.F32.Spec

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open FloatLib.Floats
open Mathri.F32 (ax_toNat bits32_lt wordOf)

set_option maxRecDepth 4000 in
/-- Below the word `0x39800000`, `|x| < 2^-12`. -/
theorem tiny_lt {x : Binary32} (hx : F32.Fin32 x)
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat) :
    |F32.val x| ≤ 1 / 2 ^ 12 := by
  rw [ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl] at h
  by_cases h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · exact (abs_lt_of_exp0 h0).le.trans (by norm_num)
  rw [abs_of_word hx h0]
  have hm : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
    have : ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 ≤ 2 ^ 24)
  have hE : (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ -36 := by omega
  calc ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150)
      ≤ 2 ^ 24 * 2 ^ (-36 : ℤ) :=
        mul_le_mul hm (zpow_le_zpow_right₀ (by norm_num) hE) (by positivity) (by positivity)
    _ = 1 / 2 ^ 12 := by norm_num

set_option maxRecDepth 4000 in
/-- From the word `0x39800000` up, `|x| ≥ 2^-12`. -/
theorem tiny_ge {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬(wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat) :
    1 / 2 ^ 12 ≤ |F32.val x| := by
  rw [ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl] at h
  have h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by omega
  rw [abs_of_word hx h0]
  have hm : (2 ^ 23 : ℝ) ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ 23 ≤ 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23)
  have hE : (-35 : ℤ) ≤ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
    have := bits32_lt x
    omega
  calc (1 : ℝ) / 2 ^ 12 = 2 ^ 23 * 2 ^ (-35 : ℤ) := by norm_num
    _ ≤ _ := mul_le_mul hm (zpow_le_zpow_right₀ (by norm_num) hE) (by positivity) (by positivity)

/-- `|a - arctan a| ≤ 2^-24·arctan a` on `[0, 2^-12]`. -/
theorem tiny_atan_real {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / 2 ^ 12) :
    |a - Real.arctan a| ≤ 1 / 2 ^ 24 * Real.arctan a := by
  have ha1 : |a| < 1 := by rw [abs_of_nonneg h0]; linarith only [h]
  have hs := Mathri.Real.atan_series_err ha1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  rw [abs_of_nonneg h0] at hs
  have ht : a ^ 2 ≤ 1 / 2 ^ 24 := by
    have := pow_le_pow_left₀ h0 h 2; norm_num at this ⊢; linarith only [this]
  have ht0 : 0 ≤ a ^ 2 := sq_nonneg a
  have h3 : a ^ 3 ≤ a * (1 / 2 ^ 24) := by
    rw [pow_succ', show a ^ 2 = a ^ 2 from rfl]
    exact mul_le_mul_of_nonneg_left ht h0
  have h5 : a * (a ^ 2) ^ 2 / (1 - a ^ 2) ≤ a * (1 / 2 ^ 47) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [div_le_iff₀ (by linarith only [ht])]
    have : (a ^ 2) ^ 2 ≤ (1 / 2 ^ 24) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have h' : (1 / 2 ^ 47 : ℝ) * (1 - 1 / 2 ^ 24) ≤ 1 / 2 ^ 47 * (1 - a ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) (by norm_num)
    norm_num at this h' ⊢; linarith only [this, h']
  have hb := abs_le.1 hs
  have h3' : 0 ≤ a ^ 3 := by positivity
  rw [abs_le]; constructor <;> nlinarith only [hb.1, hb.2, h3, h5, h3', h0]

/-- `|a - arcsin a| ≤ 2^-24·arcsin a` on `[0, 2^-12]`. -/
theorem tiny_asin_real {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / 2 ^ 12) :
    |a - Real.arcsin a| ≤ 1 / 2 ^ 24 * Real.arcsin a := by
  set θ := Real.arcsin a with hθ
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.2 h0
  have hsθ : Real.sin θ = a := Real.sin_arcsin (by linarith only [h0]) (by linarith only [h])
  have hp := Real.pi_gt_three
  have hθ1 : θ ≤ 1 := by
    rw [hθ, Real.arcsin_le_iff_le_sin ⟨by linarith only [h0], by linarith only [h]⟩
      ⟨by linarith only [hp], by linarith only [hp]⟩]
    have := Real.sin_gt_sub_cube (x := 1) (by norm_num)
    linarith only [this, h]
  rcases eq_or_lt_of_le hθ0 with hz | hpos
  · have : a = 0 := by rw [← hsθ, ← hz, Real.sin_zero]
    rw [← hz, this]; simp
  have hle : a ≤ θ := hsθ ▸ (Real.sin_lt hpos).le
  have hlo := Real.sin_gt_sub_cube hpos
  rw [hsθ] at hlo
  -- `θ ≤ 2a`, so `θ³/6 ≤ θ·(2a)²/6 ≤ 2^-24·θ`
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith only [hθ0, hθ1]
  have hθ3 : θ ^ 3 / 6 ≤ θ / 6 := by nlinarith only [hθ2, hθ0]
  have h2a : θ ≤ 2 * a := by linarith only [hlo, hθ3, h0]
  have hsq : θ ^ 2 ≤ 4 / 2 ^ 24 := by
    have := pow_le_pow_left₀ hθ0 (h2a.trans (by linarith only [h] : 2 * a ≤ 2 / 2 ^ 12)) 2
    norm_num at this ⊢; linarith only [this]
  have hc : θ ^ 3 / 6 ≤ 1 / 2 ^ 24 * θ := by
    have := mul_le_mul_of_nonneg_left hsq hθ0
    have e3 : θ ^ 3 = θ * θ ^ 2 := by ring
    linarith only [this, e3, hθ0]
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])]
  linarith only [hlo, hc]

end Mathri.Atan
