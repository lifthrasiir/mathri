/-
Facts about Schraudolph's trick, which reads the bits of a binary32 as the integer `2^23·(E + φ)` and
takes `2^(E - 127)·(1 + φ)` for `2^(E + φ - 127)`:

* `lin_two_rpow`: `2^φ ≤ 1 + φ ≤ (107/100)·2^φ` for `0 ≤ φ ≤ 1`, the chord of `2^φ` against `1 + φ`;
* `sch_ratio`: the word `W = N·2^15 + 0x3f7a8000` (`N` an integer) is within a factor `15/16 … 17/16` of
  `2^z` whenever `|N/256 - z| ≤ 1/128`: the shift by `-11/256` centres the chord's error.
-/
module

public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Real

/-- `a^n ≤ q^n` gives `a ≤ q` for `a, q ≥ 0`. -/
private theorem le_of_pow_le {a q : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (h : a ^ n ≤ q ^ n) : a ≤ q :=
  (pow_le_pow_iff_left₀ ha hq hn).1 h

/-- `(2^(m/256))^256 = 2^m`. -/
private theorem two_rpow_div256_pow (m : ℕ) : ((2 : ℝ) ^ ((m : ℝ) / 256)) ^ 256 = 2 ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show ((m : ℝ) / 256 * ((256 : ℕ) : ℝ)) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- `2^(13/256) ≤ 16/15`. -/
private theorem two_rpow_13 : (2 : ℝ) ^ ((13 : ℝ) / 256) ≤ 16 / 15 := by
  refine le_of_pow_le (n := 256) (by norm_num) (two_rpow_pos _).le (by norm_num) ?_
  have := two_rpow_div256_pow 13
  push_cast at this
  rw [this]; norm_num

/-- `1.02 ≤ 2^(9/256)`. -/
private theorem two_rpow_9 : (102 / 100 : ℝ) ≤ 2 ^ ((9 : ℝ) / 256) := by
  refine le_of_pow_le (n := 256) (by norm_num) (by norm_num) (two_rpow_pos _).le ?_
  have := two_rpow_div256_pow 9
  push_cast at this
  rw [this]; norm_num

/-- **The chord of `2^φ`**: `2^φ ≤ 1 + φ ≤ 1.07·2^φ` on `[0, 1]`. -/
theorem lin_two_rpow {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    (2 : ℝ) ^ φ ≤ 1 + φ ∧ 1 + φ ≤ 107 / 100 * (2 : ℝ) ^ φ := by
  constructor
  · have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
    norm_num at this
    linarith only [this]
  · obtain ⟨hl, -⟩ := ln2_mem
    have hl2 : (693 / 1000 : ℝ) ≤ Real.log 2 := by
      refine le_trans ?_ hl
      unfold ln2Lo; norm_num
    have hx : 0 ≤ φ * Real.log 2 := mul_nonneg h0 (by linarith only [hl2])
    have hq := Real.quadratic_le_exp_of_nonneg hx
    rw [two_rpow_eq]
    have e1 : 693 / 1000 * φ ≤ φ * Real.log 2 := by nlinarith only [hl2, h0]
    have e2 : (693 / 1000 * φ) ^ 2 ≤ (φ * Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) e1 2
    have e3 : 1 + φ ≤ 107 / 100 * (1 + 693 / 1000 * φ + (693 / 1000 * φ) ^ 2 / 2) := by
      nlinarith only [sq_nonneg (φ - 1 / 2)]
    nlinarith only [hq, e1, e2, e3]

/-- **Schraudolph's trick**: `2^e·(1 + φ)` is within `1/16` of `2^z` for `w = e + φ + 11/256`, `|w - z| ≤ 1/128`. -/
theorem sch_ratio_gen {e : ℤ} {φ w z : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hN : w - 11 / 256 = (e : ℝ) + φ) (hz : |w - z| ≤ 1 / 128) :
    |(2 : ℝ) ^ e * (1 + φ) - 2 ^ z| ≤ 1 / 16 * 2 ^ z := by
  obtain ⟨hc1, hc2⟩ := lin_two_rpow hφ0 hφ1
  set P : ℝ := (2 : ℝ) ^ e with hP
  have hP0 : 0 < P := by positivity
  -- `2^v` with `v = E - 127 + φ`
  have hv : (2 : ℝ) ^ (w - 11 / 256) = P * 2 ^ φ := by
    rw [hN, two_rpow_add, hP, ← two_rpow_int]
  have hz' := abs_le.1 hz
  -- the target against `v`: `v - z ∈ [-13/256, -9/256]`
  have hzl : (2 : ℝ) ^ (-(13 : ℝ) / 256) ≤ 2 ^ (w - 11 / 256 - z) :=
    two_rpow_le (by linarith only [hz'.1, hz'.2])
  have hzh : (2 : ℝ) ^ (w - 11 / 256 - z) ≤ 2 ^ (-(9 : ℝ) / 256) :=
    two_rpow_le (by linarith only [hz'.1, hz'.2])
  have hsplit : (2 : ℝ) ^ (w - 11 / 256 - z) * 2 ^ z = P * 2 ^ φ := by
    rw [← two_rpow_add, show w - 11 / 256 - z + z = w - 11 / 256 by ring, hv]
  -- `2^(-13/256) ≥ 15/16`, `2^(-9/256) ≤ 1/1.02`
  have hlo : (15 : ℝ) / 16 ≤ 2 ^ (-(13 : ℝ) / 256) := by
    have e : (2 : ℝ) ^ (-(13 : ℝ) / 256) * 2 ^ ((13 : ℝ) / 256) = 1 := by
      rw [← two_rpow_add]; norm_num
    have hp := two_rpow_pos (-(13 : ℝ) / 256)
    have hq := two_rpow_pos ((13 : ℝ) / 256)
    nlinarith only [e, hp, hq, two_rpow_13]
  have hhi : (2 : ℝ) ^ (-(9 : ℝ) / 256) * (102 / 100) ≤ 1 := by
    have e : (2 : ℝ) ^ (-(9 : ℝ) / 256) * 2 ^ ((9 : ℝ) / 256) = 1 := by
      rw [← two_rpow_add]; norm_num
    have hp := two_rpow_pos (-(9 : ℝ) / 256)
    nlinarith only [e, hp, two_rpow_9]
  have hZ := two_rpow_pos z
  have hR := two_rpow_pos (w - 11 / 256 - z)
  have hPφ : 0 < P * 2 ^ φ := mul_pos hP0 (two_rpow_pos _)
  -- `P·2^φ ≤ P(1+φ) ≤ 1.07·P·2^φ`
  have hy1 : P * 2 ^ φ ≤ P * (1 + φ) := mul_le_mul_of_nonneg_left hc1 hP0.le
  have hy2 : P * (1 + φ) ≤ 107 / 100 * (P * 2 ^ φ) := by nlinarith only [mul_le_mul_of_nonneg_left hc2 hP0.le]
  rw [abs_le]
  constructor
  · -- lower: `P(1+φ) ≥ P·2^φ = 2^(v-z)·2^z ≥ 15/16·2^z`
    have : 15 / 16 * 2 ^ z ≤ P * 2 ^ φ := by
      rw [← hsplit]
      exact mul_le_mul_of_nonneg_right (hlo.trans hzl) hZ.le
    nlinarith only [this, hy1, hZ]
  · -- upper: `P(1+φ) ≤ 1.07·2^(v-z)·2^z ≤ 1.07/1.02·2^z ≤ 17/16·2^z`
    have h1 : (2 : ℝ) ^ (w - 11 / 256 - z) ≤ 100 / 102 := by
      refine hzh.trans ?_
      nlinarith only [hhi, two_rpow_pos (-(9 : ℝ) / 256)]
    have h2 : P * 2 ^ φ ≤ 100 / 102 * 2 ^ z := by
      rw [← hsplit]
      exact mul_le_mul_of_nonneg_right h1 hZ.le
    nlinarith only [h2, hy2, hZ]

/-- **Schraudolph's trick in binary32**: within `1/16` of `2^z` for `|N/256 - z| ≤ 1/128`. -/
theorem sch_ratio {E F : ℤ} {z : ℝ} (hF0 : 0 ≤ F) (hF1 : F < 2 ^ 23) {N : ℤ}
    (hN : (N : ℝ) / 256 - 11 / 256 = ((E : ℝ) - 127) + (F : ℝ) / 2 ^ 23)
    (hz : |(N : ℝ) / 256 - z| ≤ 1 / 128) :
    |(2 : ℝ) ^ (E - 127) * (1 + (F : ℝ) / 2 ^ 23) - 2 ^ z| ≤ 1 / 16 * 2 ^ z := by
  have hφ0 : (0 : ℝ) ≤ (F : ℝ) / 2 ^ 23 := by positivity
  have hφ1 : (F : ℝ) / 2 ^ 23 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (F : ℝ) < 2 ^ 23 := by exact_mod_cast hF1
    linarith only [this]
  exact sch_ratio_gen (e := E - 127) hφ0 hφ1 (by push_cast; exact hN) hz

end Mathri.Real
