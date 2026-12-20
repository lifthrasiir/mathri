/-
The binary64 `tgamma` below `2^-56`: `Γ(x)` is within `2` of `1/x` (`Mathri.Real.gamma_small_pos`),
far below an ulp, so `RN(1/x)` is within an ulp (`tgDiv_spec`); `±∞` from `|x| ≤ 2^-1024`, where
`|Γ(x)|` passes the largest finite value (`tgInf_spec`).
-/
module

public import Mathri.Tgamma.F64.Fn
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.Big
import Mathri.Real.GammaBounds
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.SignBit
import Mathri.F64.EFT
import Mathri.Tgamma.F64.Red

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Pow
open Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- `|x|` from a zero exponent field. -/
private theorem abs_sub_word {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
  rw [val_of_word_sub x (by omega), abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul, show ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63
    by omega]

/-- `1/x - Γ(x)` is at most `2`, and `|Γ(x)| ≥ 1/|x| - 2`, for `0 < |x| ≤ 1/4`. -/
private theorem gamma_tiny {v : ℝ} (h0 : v ≠ 0) (h1 : |v| ≤ 1 / 4) :
    |1 / v - _root_.Real.Gamma v| ≤ 2 ∧ 1 / |v| - 2 ≤ |_root_.Real.Gamma v| ∧
      (0 < v ↔ 0 < _root_.Real.Gamma v) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [abs_of_neg h] at h1 ⊢
    obtain ⟨a, b⟩ := Mathri.Real.gamma_small_neg h (by linarith only [h1])
    have e : 1 / v = -(1 / -v) := by rw [div_neg, neg_neg]
    have hp : 0 < 1 / -v := one_div_pos.2 (by linarith only [h])
    refine ⟨?_, ?_, ⟨fun h' => absurd h' (by linarith only [h]), fun h' => by linarith only [h', b, hp]⟩⟩
    · rw [abs_le]; constructor <;> linarith only [a, b, e]
    · rw [abs_of_neg (by linarith only [b, hp])]; linarith only [b, a]
  · rw [abs_of_pos h] at h1 ⊢
    obtain ⟨a, b⟩ := Mathri.Real.gamma_small_pos h h1
    have hp : 0 < 1 / v := by positivity
    have hg : 0 < _root_.Real.Gamma v := _root_.Real.Gamma_pos_of_pos h
    refine ⟨?_, ?_, ⟨fun _ => hg, fun _ => h⟩⟩
    · rw [abs_le]; constructor <;> linarith only [a, b]
    · rw [abs_of_pos hg]; exact a

/-- Below `2^-56`. -/
private theorem tiny_lt {x : Binary64} (fx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000) : |val x| < 1 / 2 ^ 56 := by
  have := abs_lt_of_word fx (T := 967) (by norm_num) (by omega)
  have e : (2 : ℝ) ^ (((967 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 56 := by norm_num
  rwa [e] at this

set_option maxRecDepth 100000 in
/-- **`±∞` near `0`**: `0 < |x| ≤ 2^-1024`. -/
theorem tgInf_spec {x : Binary64} (h0 : val x ≠ 0)
    (ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0004000000000001) :
    Close64 (tgInf (word64 x)) (_root_.Real.Gamma (val x)) 0 := by
  have hx := abs_sub_word (x := x) (by omega)
  have hP : (2 : ℝ) ^ 1074 = 2 ^ 50 * 2 ^ 1024 := by rw [← pow_add]
  have h3 : (2 : ℝ) < 2 ^ 971 :=
    lt_of_eq_of_lt (pow_one 2).symm (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  have hP4 : (4 : ℝ) ≤ 2 ^ 1024 :=
    le_of_eq_of_le (by norm_num : (4 : ℝ) = 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hb : |val x| ≤ 1 / 2 ^ 1024 := by
    rw [hx]
    have : ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) ≤ 2 ^ 50 := by
      exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 2 ^ 50)
    calc ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ)
        ≤ 2 ^ 50 * 2 ^ (-1074 : ℤ) := mul_le_mul_of_nonneg_right this (two_zpow_pos _).le
      _ = 1 / 2 ^ 1024 := by
        rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, hP]
        field_simp
  have hpos : 0 < |val x| := abs_pos.2 h0
  have hinv : 2 ^ 1024 ≤ 1 / |val x| := by
    have hP0 : (0 : ℝ) < 2 ^ 1024 := by positivity
    generalize (2 : ℝ) ^ 1024 = P at hb hP0 ⊢
    rw [le_div_iff₀ hpos]; rw [le_div_iff₀ hP0] at hb; linarith only [hb]
  have hb4 : |val x| ≤ 1 / 4 := hb.trans (one_div_le_one_div_of_le (by norm_num) hP4)
  obtain ⟨-, g2, g3⟩ := gamma_tiny h0 hb4
  have hG0 : _root_.Real.Gamma (val x) ≠ 0 := _root_.Real.Gamma_ne_zero (fun m hm => by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact h0 (by rw [hm, h]; simp)
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h
      have h2 : |val x| = m := by rw [hm, abs_neg, Nat.abs_cast]
      linarith only [h1, h2, hb4])
  -- the sign of `x` is the sign bit of its word
  have hsx : (word64 x < 0x8000000000000000#64) ↔ 0 < val x := by
    have hv := val_of_word_sub x (by omega)
    have hl := toNatBits_lt64 x
    rw [BitVec.lt_def, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    simp only [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
    have hm : (0 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
      positivity
    by_cases hs : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1
    · simp only [hs, ite_true, neg_mul] at hv
      constructor
      · intro h; omega
      · intro h; linarith only [h, hv, hm]
    · simp only [hs, ite_false, one_mul] at hv
      constructor
      · intro _; exact lt_of_le_of_ne (hv ▸ hm) (Ne.symm h0)
      · intro _; omega
  refine Or.inr ⟨?_, ?_⟩
  · unfold tgInf infOf64
    by_cases hp : 0 < val x
    · rw [and_sign_lt _ (hsx.2 hp), ite_eq_right (not_lt.2 (g3.1 hp).le)]; rfl
    · rw [and_sign_ge _ (fun h => hp (hsx.1 h)),
        ite_eq_left (lt_of_le_of_ne (not_lt.1 (fun h => hp (g3.2 h))) hG0)]
      rfl
  · rw [zpow_zero, one_mul, max64_def]
    have hu : 0 ≤ F64.ulp (_root_.Real.Gamma (val x)) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
    generalize (2 : ℝ) ^ 1024 = P at hinv ⊢
    generalize (2 : ℝ) ^ 971 = Q at h3 ⊢
    have k : P - 2 ≤ |_root_.Real.Gamma (val x)| + F64.ulp (_root_.Real.Gamma (val x)) := by
      linarith only [hinv, g2, hu]
    exact lt_of_lt_of_le (by linarith only [h3]) k

/-- **`RN(1/x)`**: `2^-1024 < |x| < 2^-56`. -/
theorem tgDiv_spec {x : Binary64} (fx : Fin64 x)
    (ha1 : 0x0004000000000001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (ha2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000) :
    Close64 (f64w wOne64 / x) (_root_.Real.Gamma (val x)) 0 := by
  have ea : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (971 : ℤ) * 2 ^ (103 : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
  have hlo : (1 + 2 ^ 50) * 2 ^ (-1074 : ℤ) ≤ |val x| := by
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · rw [abs_sub_word hs]
      have : (1 + 2 ^ 50 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 + 2 ^ 50 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
      exact mul_le_mul_of_nonneg_right this (two_zpow_pos _).le
    · have := (le_abs_of_word fx (T := 1) (by norm_num) (by omega)).1
      refine le_trans ?_ this
      rw [show ((1 : ℕ) : ℤ) - 1023 = -1074 + 52 by norm_num, zpow_add₀ (by norm_num)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num : (1 + 2 ^ 50 : ℝ) ≤ 2 ^ (52 : ℤ))
        (two_zpow_pos _).le
  have hhi := tiny_lt fx ha2
  have hpos : 0 < |val x| := lt_of_lt_of_le (by positivity) hlo
  have h0 : val x ≠ 0 := abs_pos.1 hpos
  obtain ⟨g1, g2, -⟩ := gamma_tiny h0 (hhi.le.trans (by norm_num))
  obtain ⟨f1, v1⟩ : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = ((1 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  rw [Rat.cast_one] at v1
  -- `1/x` is at most the largest finite value
  have hq : |val (f64w wOne64) / val x| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [posMax_eq, v1, abs_div, abs_one]
    have hK := two_zpow_pos (971 : ℤ)
    have hA := two_zpow_pos (-1074 : ℤ)
    generalize (2 : ℝ) ^ (-1074 : ℤ) = A at ea hlo hA
    generalize (2 : ℝ) ^ (971 : ℤ) = K at ea hK ⊢
    have hc : 0 < (1 + 2 ^ 50) * A := by positivity
    calc 1 / |val x| ≤ 1 / ((1 + 2 ^ 50) * A) := one_div_le_one_div_of_le hc hlo
      _ = K * 2 ^ (103 : ℤ) / (1 + 2 ^ 50) := by
        rw [div_eq_div_iff hc.ne' (by positivity)]; linear_combination (-(1 + 2 ^ 50 : ℝ)) * ea
      _ ≤ 9007199254740991 * K := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left
          (show (2 : ℝ) ^ (103 : ℤ) ≤ 9007199254740991 * (1 + 2 ^ 50) by norm_num) hK.le
        linarith only [this]
  have fq : Fin64 (f64w wOne64 / x) := by
    unfold Fin64 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hDiv]
    refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee f1 fx ?_ hq
    cases hz : (ExecFloat.Binary.toModel x).isZero
    · rfl
    · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) h0
  refine Or.inl ⟨fq, ?_⟩
  rw [div_val fx fq, v1, zpow_zero, one_mul]
  refine faithful ?_
  have hu : (2 : ℝ) ^ ((54 : ℤ) - 52) ≤ F64.ulp (_root_.Real.Gamma (val x)) := by
    refine ulp_ge_pow ?_
    have : (2 : ℝ) ^ 56 ≤ 1 / |val x| := by
      rw [le_div_iff₀ hpos]; rw [lt_div_iff₀ (by positivity)] at hhi; linarith only [hhi]
    have e : (2 : ℝ) ^ (54 : ℤ) = 2 ^ 54 := by norm_num
    rw [e]
    linarith only [this, g2]
  have e : (2 : ℝ) ^ ((54 : ℤ) - 52) = 4 := by norm_num
  rw [e] at hu
  linarith only [hu, g1]

end Mathri.Tgamma
