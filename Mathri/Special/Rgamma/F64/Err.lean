/-
The operations of the binary64 `rgamma` on approximate values: relative errors through a product (`mulR`)
and a quotient (`quotR`), what `tgamma` within an ulp is worth (`relT`), the last rounding (`last4`), and
the exact product by 16 up to the largest finite value (`mul16`).
-/
module

public import Mathri.F64.EFT
public import Mathri.F64.Result
import Mathri.Special.F64.CallD
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special
import Mathlib.Tactic.Linarith

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem big_le {m : ℕ} (h : m ≤ 1023) : (2 : ℝ) ^ m ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) h

/-- A product. -/
theorem mulR {A B : Binary64} {a b e f : ℝ} (fA : Fin64 A) (fB : Fin64 B) (he0 : 0 ≤ e) (hf0 : 0 ≤ f)
    (he : e ≤ 1 / 2 ^ 46) (hf : f ≤ 1 / 2 ^ 46) (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : |a * b| ≤ 2 ^ 100)
    (hA : |val A - a| ≤ e * |a|) (hB : |val B - b| ≤ f * |b|) :
    Fin64 (A * B) ∧ |val (A * B) - a * b| ≤ (e + f + 5 / 2 ^ 55) * |a * b| := by
  have hp1 : 1 ≤ |a * b| := by rw [abs_mul]; exact one_le_mul_of_one_le_of_one_le ha hb
  have h1 : |val A * val B - a * b| ≤ (e + f + 1 / 2 ^ 92) * |a * b| := by
    have e1 : val A * val B - a * b = (val A - a) * (val B - b) + a * (val B - b) + (val A - a) * b := by
      ring
    have k1 : |(val A - a) * (val B - b)| ≤ (e * |a|) * (f * |b|) := by rw [abs_mul]; gcongr
    have k2 : |a * (val B - b)| ≤ |a| * (f * |b|) := by rw [abs_mul]; gcongr
    have k3 : |(val A - a) * b| ≤ (e * |a|) * |b| := by rw [abs_mul]; gcongr
    have k4 := abs_add_le ((val A - a) * (val B - b) + a * (val B - b)) ((val A - a) * b)
    have k5 := abs_add_le ((val A - a) * (val B - b)) (a * (val B - b))
    have k6 : e * f * (|a| * |b|) ≤ 1 / 2 ^ 46 * (1 / 2 ^ 46) * (|a| * |b|) := by gcongr
    rw [e1, abs_mul a b]
    norm_num at k6 ⊢
    linarith only [k1, k2, k3, k4, k5, k6]
  have hAB : |val A * val B| ≤ (1 + 1 / 2 ^ 44) * |a * b| := by
    have := abs_sub_abs_le_abs_sub (val A * val B) (a * b)
    have k : (e + f + 1 / 2 ^ 92) * |a * b| ≤ 1 / 2 ^ 44 * |a * b| := by
      gcongr; norm_num at he hf ⊢; linarith only [he, hf]
    linarith only [this, h1, k]
  have fP : Fin64 (A * B) := mul_fin fA fB (by
    refine (hAB.trans ?_).trans (big_le (m := 102) (by norm_num))
    norm_num at hab ⊢; linarith only [hab])
  refine ⟨fP, ?_⟩
  rw [mul_val fP]
  have h4 := rn64 (val A * val B)
  have := abs_sub_le (Model.roundAt fmt (val A * val B)) (val A * val B) (a * b)
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  generalize (1 : ℝ) / 2 ^ 1000 = β at *
  rw [abs_mul a b] at *
  norm_num at h1 hAB h4 b1 ⊢
  linarith only [this, h4, h1, hAB, b1, hp1]

/-- A quotient, before it rounds. -/
theorem quotR {A B a b e f : ℝ} (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : e ≤ 1 / 2 ^ 46) (hf : f ≤ 1 / 2 ^ 46)
    (hb : b ≠ 0) (hA : |A - a| ≤ e * |a|) (hB : |B - b| ≤ f * |b|) :
    B ≠ 0 ∧ |A / B - a / b| ≤ (e + f + 1 / 2 ^ 88) * |a / b| := by
  have hb0 : 0 < |b| := abs_pos.2 hb
  have hBl : (1 - f) * |b| ≤ |B| := by
    have h1 := abs_sub_abs_le_abs_sub b B
    rw [abs_sub_comm] at h1
    linarith only [h1, hB]
  have hf1 : (1 : ℝ) / 2 ≤ 1 - f := by norm_num at hf ⊢; linarith only [hf]
  have hB0 : 0 < |B| := lt_of_lt_of_le (mul_pos (by linarith only [hf1]) hb0) hBl
  have hB' : B ≠ 0 := abs_pos.1 hB0
  refine ⟨hB', ?_⟩
  have e1 : A / B - a / b = ((A - a) - a / b * (B - b)) / B := by field_simp; ring
  have h1 : |(A - a) - a / b * (B - b)| ≤ (e + f) * |a| := by
    refine (abs_sub _ _).trans ?_
    have : |a / b * (B - b)| ≤ f * |a| := by
      rw [abs_mul, abs_div]
      calc |a| / |b| * |B - b| ≤ |a| / |b| * (f * |b|) := by gcongr
        _ = f * |a| := by field_simp
    linarith only [this, hA]
  rw [e1, abs_div, div_le_iff₀ hB0]
  refine h1.trans ?_
  have h3 : |a / b| * |b| = |a| := by rw [abs_div]; field_simp
  calc (e + f) * |a| ≤ ((e + f + 1 / 2 ^ 88) * (1 - f)) * |a| := by
        gcongr
        have k1 : e * f ≤ 1 / 2 ^ 46 * (1 / 2 ^ 46) := by gcongr
        have k2 : f * f ≤ 1 / 2 ^ 46 * (1 / 2 ^ 46) := by gcongr
        norm_num at k1 k2 hf ⊢
        linarith only [k1, k2, hf]
    _ = (e + f + 1 / 2 ^ 88) * |a / b| * ((1 - f) * |b|) := by rw [← h3]; ring
    _ ≤ (e + f + 1 / 2 ^ 88) * |a / b| * |B| := by gcongr

/-- Within an ulp, relatively, from `2^-1019` on. -/
theorem relT {y g : ℝ} (hg : 1 / 2 ^ 1019 ≤ |g|) (h : |y - g| ≤ ulp g) :
    |y - g| ≤ 9 / 2 ^ 55 * |g| := by
  have h1 := ulp64_le g
  have e : (1 : ℝ) / 2 ^ 1074 = 1 / 2 ^ 55 * (1 / 2 ^ 1019) := by
    rw [one_div_mul_one_div, ← pow_add]
  have h2 : (1 : ℝ) / 2 ^ 55 * (1 / 2 ^ 1019) ≤ 1 / 2 ^ 55 * |g| := by gcongr
  rw [e] at h1
  linarith only [h, h1, h2]

/-- The last rounding, on a value within `2.375·2^-53` relatively. -/
theorem last4 {z v : ℝ} (h : |z - v| ≤ 19 / 2 ^ 56 * |v|) :
    |Model.roundAt fmt z - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have h1 := roundAt_err z
  have h2 := ulp_ge v
  have h3 := ulp64_ge_min v
  have e1 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have e2 : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 * 2 ^ (-1074 : ℤ) := by
    rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  unfold u η at h1
  rw [e1, e2] at h1
  rw [e1] at h2
  generalize (2 : ℝ) ^ (-1074 : ℤ) = β at *
  have h4 := abs_sub_abs_le_abs_sub z v
  have h5 := abs_sub_le (Model.roundAt fmt z) z v
  have v0 := abs_nonneg v
  norm_num at h h1 h2 ⊢
  linarith only [h, h1, h2, h3, h4, h5, v0]

/-- The last rounding of a value of at most `2^-1023`, within `2^-49` relatively. -/
theorem last4s {z v : ℝ} (hv : |v| ≤ 9 / 8 * (1 / 2 ^ 1024)) (h : |z - v| ≤ 1 / 2 ^ 49 * |v|) :
    |Model.roundAt fmt z - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have h1 := roundAt_err z
  have h3 := ulp64_ge_min v
  have e1 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have e2 : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 * 2 ^ (-1074 : ℤ) := by
    rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have e3 : (1 : ℝ) / 2 ^ 1024 = 2 ^ 50 * 2 ^ (-1074 : ℤ) := by
    rw [show (1 : ℝ) / 2 ^ 1024 = 2 ^ (-1024 : ℤ) by rw [zpow_neg, one_div]; norm_cast,
      show (-1024 : ℤ) = 50 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  unfold u η at h1
  rw [e1, e2] at h1
  rw [e3] at hv
  have b0 := two_zpow_pos (-1074)
  generalize (2 : ℝ) ^ (-1074 : ℤ) = β at *
  have h4 := abs_sub_abs_le_abs_sub z v
  have h5 := abs_sub_le (Model.roundAt fmt z) z v
  norm_num at h hv h1 ⊢
  linarith only [h, hv, h1, h3, h4, h5, b0]

/-- Sixteen times a value below `2^1020` is exact and finite. -/
theorem mul16 {q : Binary64} (fq : Fin64 q) (h : |val q| < 2 ^ (1020 : ℤ)) :
    Fin64 (q * d64 0x4030000000000000) ∧ val (q * d64 0x4030000000000000) = 16 * val q := by
  obtain ⟨f16, v16⟩ : Fin64 (d64 0x4030000000000000) ∧ val (d64 0x4030000000000000) = ((16 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  rw [Rat.cast_ofNat] at v16
  obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fq
  have hE : ∃ n : ℤ, ∃ e' : ℤ, val q = n * 2 ^ e' ∧ |n| < 2 ^ 53 ∧ -1074 ≤ e' ∧ e' ≤ 967 := by
    by_cases hc : e ≤ 967
    · exact ⟨m, e, hv, hm, he, hc⟩
    · rw [not_le] at hc
      have e1 : (2 : ℝ) ^ e = 2 ^ (e - 967).toNat * 2 ^ (967 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]; congr 1; ring
      have e2 : val q = ((m * 2 ^ (e - 967).toNat : ℤ) : ℝ) * 2 ^ (967 : ℤ) := by
        rw [hv, e1]; push_cast; ring
      refine ⟨_, 967, e2, ?_, by norm_num, le_rfl⟩
      have p := two_zpow_pos 967
      rw [e2, abs_mul, abs_of_pos p, show (1020 : ℤ) = ((53 : ℕ) : ℤ) + 967 by norm_num,
        zpow_add₀ (by norm_num), zpow_natCast] at h
      exact_mod_cast lt_of_mul_lt_mul_right h p.le
  obtain ⟨n, e', hv', hn, h1, h2⟩ := hE
  have e4 : (2 : ℝ) ^ (e' + 4) = 2 ^ e' * 16 := by rw [zpow_add₀ (by norm_num)]; norm_num
  have g : OnGrid (val q * val (d64 0x4030000000000000)) :=
    ⟨n, e' + 4, by rw [hv', v16, e4]; ring, hn, by omega⟩
  have fm : Fin64 (q * d64 0x4030000000000000) := by
    unfold Fin64 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hMul]
    refine Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ fmt_ieee fq f16 ?_
    change |val q| * |val (d64 0x4030000000000000)| ≤ (Model.posMaxFinite fmt).toReal
    rw [posMax_eq, ← abs_mul, hv', v16, show (n : ℝ) * 2 ^ e' * 16 = n * 2 ^ (e' + 4) by rw [e4]; ring,
      abs_mul, abs_of_pos (two_zpow_pos _)]
    have k1 : |(n : ℝ)| ≤ 9007199254740991 := by
      exact_mod_cast (by omega : |n| ≤ 9007199254740991)
    have k2 : (2 : ℝ) ^ (e' + 4) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    gcongr
  exact ⟨fm, by rw [mul_exact fm g, v16]; ring⟩

end Mathri.Special.Rgamma
