/-
The input of the binary64 `atan`/`asin`/`acos` accurate path, read off the word `w` of `x`:

* `arc_word`: for `|x| ≥ 2^-55`, `x` is normal, `|x| = M·2^(E-1075)` (`M = arcM w`, `E = arcE w`),
  `arcA w = |x|·F` exactly, and the sign bit is the sign of `x`;
* `arc_word_one`, `arc_word_lt1`, `arc_word_isq`: the comparisons of `w % 2^63` with the words of
  `1`, of the binary64 below `1`, and of `RN(1/√2)`;
* `arc_word_big`: for `1 < |x| < 2^54`, `X = M·2^138` and `Y = 2^(1213-E)` with `Y/X = 1/|x|`.
-/
module

public import Mathri.Atan.F64.CR.Acc
public import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The decoded input**, for a finite `x` with `|x| ≥ 2^-55`. -/
theorem arc_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 55 ≤ |val x|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      968 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 2046 ∧
      |val x| = (arcM (ExecFloat.Binary.toNatBits x) : ℝ) *
        2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) ∧
      (arcA (ExecFloat.Binary.toNatBits x) : ℝ) = |val x| * 2 ^ 190 ∧
      val x = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * |val x| := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hw64 := toNatBits_lt64 x
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 55 := by
      rw [show (1 : ℝ) / 2 ^ 55 = 2 ^ (-55 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact absurd (h1.trans_le h2) (not_lt.2 hlo)
  have hv := val_word hx hn
  rw [← hw] at hv
  have habs : |val x| = wordAbs (w % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  have hwa : wordAbs (w % 2 ^ 63) = (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) := by
    unfold wordAbs arcM arcE
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  have hE1 : 968 ≤ arcE w := by
    by_contra h
    have h1 := (wordAbs_bounds (w % 2 ^ 63)).2
    have h2 : (2 : ℝ) ^ (((w % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 1 / 2 ^ 55 := by
      rw [show (1 : ℝ) / 2 ^ 55 = 2 ^ (-55 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by unfold arcE at h; omega)
    rw [habs] at hlo
    exact absurd (h1.trans_le h2) (not_lt.2 hlo)
  have hE2 : arcE w ≤ 2046 := by
    have := (fin_iff_word64 x).1 hx; unfold arcE; omega
  refine ⟨hn, hE1, hE2, habs.trans hwa, ?_, ?_⟩
  · rw [habs, hwa]
    unfold arcA
    push_cast
    rw [mul_assoc, ← zpow_natCast, show (((arcE w - 885 : ℕ) : ℤ)) = ((arcE w : ℤ) - 1075) + 190 by omega,
      zpow_add₀ (by norm_num)]
    norm_num
  · rw [habs, hv]
    by_cases h : w < 2 ^ 63
    · have hs : arcS w = false := by unfold arcS; simp only [decide_eq_false_iff_not]; omega
      rw [hs, ite_eq_left h]; simp
    · have hs : arcS w = true := by unfold arcS; simp only [decide_eq_true_eq]; omega
      rw [hs, ite_eq_right h]; simp

/-- The value of a word with exponent field `E` and fraction `0`. -/
private theorem arc_wa_pow (E : ℕ) : wordAbs (E * 2 ^ 52) = 2 ^ ((E : ℤ) - 1075) * 2 ^ 52 := by
  unfold wordAbs
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num)]
  push_cast; ring

private theorem arc_wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem arc_wa_one1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem arc_wa_isq : wordAbs wISq2N = 6369051672525773 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem arc_wa_isq1 : wordAbs (wISq2N - 1) = 1592262918131443 / 2 ^ 51 := by unfold wordAbs; norm_num

/-- `|x| ≤ 1` against the word of `1`. -/
theorem arc_word_one {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3ff0000000000000 → |val x| ≤ 1) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3ff0000000000000 → 1 < |val x|) := by
  obtain ⟨h1, h2, h3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
  rw [arc_wa_one] at h1 h2 h3
  refine ⟨fun h => ?_, fun h => h3 (by omega)⟩
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact (h1 h).le
  · exact (h2 h).le

/-- `|x| < 1` puts `|x|` at most the binary64 below `1`. -/
theorem arc_word_lt1 {x : Binary64} (hx : Fin64 x) (h : |val x| < 1)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) : |val x| ≤ 1 - 1 / 2 ^ 53 := by
  obtain ⟨-, -, h3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
  obtain ⟨g1, g2, -⟩ := word_cmp hx (c := 0x3fefffffffffffff) (by norm_num)
  rw [arc_wa_one] at h3
  rw [arc_wa_one1] at g1 g2
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3fefffffffffffff := by
    by_contra h'
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000001 with h'' | h''
    · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
      have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.1 he
      rw [arc_wa_one] at this; linarith only [this, h]
    · linarith only [h3 (by omega), h]
  rcases Nat.lt_or_eq_of_le hw with h' | h'
  · exact (g1 h').le
  · exact (g2 h').le

/-- The comparison with `RN(1/√2)`. -/
theorem arc_word_isq {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < wISq2N → |val x| ≤ 1592262918131443 / 2 ^ 51) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wISq2N → 6369051672525773 / 2 ^ 53 ≤ |val x|) := by
  obtain ⟨h1, h2, h3⟩ := word_cmp hx (c := wISq2N) (by norm_num)
  obtain ⟨g1, g2, -⟩ := word_cmp hx (c := wISq2N - 1) (by norm_num)
  rw [arc_wa_isq] at h1 h2 h3
  rw [arc_wa_isq1] at g1 g2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Nat.lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ wISq2N - 1 by omega) with h' | h'
    · exact (g1 h').le
    · exact (g2 h').le
  · rcases Nat.lt_or_eq_of_le (show wISq2N ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega) with h' | h'
    · exact (h3 h').le
    · exact (h2 h'.symm).ge

/-- **The reciprocal of `atan` above `1`**: for `1 < |x| < 2^54`, `X = M·2^138 ∈ [F, 2F)`,
`0 < Y = 2^(1213-E) ≤ X`, and `Y/X = 1/|x|`. -/
theorem arc_word_big {w : ℕ} {a : ℝ} (hE : 968 ≤ arcE w)
    (ha : a = (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075)) (h1 : 1 < a) (h2 : a < 2 ^ 54) :
    aF ≤ arcM w * 2 ^ 138 ∧ arcM w * 2 ^ 138 < 2 * aF ∧ 0 < 2 ^ (1213 - arcE w) ∧
      2 ^ (1213 - arcE w) ≤ arcM w * 2 ^ 138 ∧
      ((2 ^ (1213 - arcE w) : ℕ) : ℝ) / ((arcM w * 2 ^ 138 : ℕ) : ℝ) = a⁻¹ := by
  set E := arcE w with hEdef
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hM2 : arcM w < 2 ^ 53 := by unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  have hMr1 : (2 : ℝ) ^ 52 ≤ arcM w := by exact_mod_cast hM1
  have hMr2 : (arcM w : ℝ) < 2 ^ 53 := by exact_mod_cast hM2
  have hp := two_zpow_pos ((E : ℤ) - 1075)
  -- the exponent
  have hElo : 1023 ≤ E := by
    by_contra h
    have : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h53 : (2 : ℝ) ^ (-53 : ℤ) * 2 ^ 53 = 1 := by norm_num
    have : a < 1 := by
      rw [ha]
      calc (arcM w : ℝ) * 2 ^ ((E : ℤ) - 1075) < 2 ^ 53 * 2 ^ ((E : ℤ) - 1075) :=
            mul_lt_mul_of_pos_right hMr2 hp
        _ ≤ 2 ^ 53 * 2 ^ (-53 : ℤ) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = 1 := by rw [mul_comm, h53]
    linarith only [this, h1]
  have hEhi : E ≤ 1076 := by
    by_contra h
    have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 54 ≤ a := by
      rw [ha]
      calc (2 : ℝ) ^ 54 = 2 ^ 52 * 2 ^ (2 : ℤ) := by norm_num
        _ ≤ (arcM w : ℝ) * 2 ^ ((E : ℤ) - 1075) := mul_le_mul hMr1 this (by norm_num) (by positivity)
    linarith only [this, h2]
  refine ⟨?_, ?_, by positivity, ?_, ?_⟩
  · unfold aF; calc 2 ^ 190 = 2 ^ 52 * 2 ^ 138 := by norm_num
      _ ≤ arcM w * 2 ^ 138 := Nat.mul_le_mul_right _ hM1
  · unfold aF; calc arcM w * 2 ^ 138 < 2 ^ 53 * 2 ^ 138 := Nat.mul_lt_mul_of_pos_right hM2 (by norm_num)
      _ = 2 * 2 ^ 190 := by norm_num
  · calc 2 ^ (1213 - E) ≤ 2 ^ 190 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ 52 * 2 ^ 138 := by norm_num
      _ ≤ arcM w * 2 ^ 138 := Nat.mul_le_mul_right _ hM1
  · rw [ha]
    push_cast
    rw [← zpow_natCast (2 : ℝ) (1213 - E), show (((1213 - E : ℕ) : ℤ)) = 138 - ((E : ℤ) - 1075) by omega,
      zpow_sub₀ (by norm_num)]
    field_simp
    norm_num

end Mathri.Atan
