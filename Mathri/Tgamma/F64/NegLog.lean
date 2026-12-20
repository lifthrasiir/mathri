/-
Real facts and the logarithm of the binary64 `tgamma`'s reflection (`Mathri.Tgamma.tgX`): the
reflection formula `Γ(-y) = (-1)^n·Γ(1 + t)Γ(1 - t)/(t·y·Γ(y))` for `-y = n + t` (`gamma_refl`),
`log(1 + δ) ≈ δ` (`log1p_near`), and `log2 q1` normalized (`tgLq_spec`).
-/
module

public import Mathri.Tgamma.F64.NegFn
public import Mathri.Log2.F64.Spec
import Mathri.Tgamma.F64.StirLog
import Mathri.Tgamma.F64.DD
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst l64KerN_main l64KerN)

set_option exponentiation.threshold 2000

/-- **The reflection**: `Γ(-y) = (-1)^n·Γ(1 + t)Γ(1 - t)/(t·y·Γ(y))`, `-y = n + t`. -/
theorem gamma_refl {y t : ℝ} {n : ℤ} (hx : -y = n + t) (ht0 : t ≠ 0) (ht : |t| < 1) (hy : 0 < y) :
    _root_.Real.Gamma (-y) = (-1) ^ n * (_root_.Real.Gamma (1 + t) * _root_.Real.Gamma (1 - t)) /
      (t * (y * _root_.Real.Gamma y)) := by
  have hs : _root_.Real.sin (_root_.Real.pi * t) ≠ 0 := by
    intro h
    rw [_root_.Real.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hk' : (k : ℝ) = t :=
      mul_right_cancel₀ _root_.Real.pi_pos.ne' (hk.trans (mul_comm _ _))
    have h1 : |(k : ℝ)| < 1 := by rw [hk']; exact ht
    have h2 : k = 0 := by
      rw [← Int.cast_abs] at h1; have : |k| < 1 := by exact_mod_cast h1
      have := abs_lt.1 this; omega
    exact ht0 (by rw [← hk', h2]; simp)
  have h1 := _root_.Real.Gamma_mul_Gamma_one_sub (-y)
  have h2 := _root_.Real.Gamma_mul_Gamma_one_sub t
  have h3 : _root_.Real.Gamma (1 - -y) = y * _root_.Real.Gamma y := by
    rw [show 1 - -y = y + 1 by ring]; exact _root_.Real.Gamma_add_one hy.ne'
  have h4 : _root_.Real.Gamma (1 + t) = t * _root_.Real.Gamma t := by
    rw [add_comm]; exact _root_.Real.Gamma_add_one ht0
  have h5 : _root_.Real.sin (_root_.Real.pi * -y) = (-1) ^ n * _root_.Real.sin (_root_.Real.pi * t) := by
    rw [hx, show _root_.Real.pi * (n + t) = _root_.Real.pi * t + n * _root_.Real.pi by ring, _root_.Real.sin_add_int_mul_pi]
  rw [h3, h5] at h1
  have hG : _root_.Real.Gamma y ≠ 0 := (_root_.Real.Gamma_pos_of_pos hy).ne'
  have hn1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_zpow]; norm_num
  have hn0 : ((-1 : ℝ) ^ n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [h4]
  have e1 : _root_.Real.Gamma (-y) = _root_.Real.pi / ((-1) ^ n * _root_.Real.sin (_root_.Real.pi * t)) / (y * _root_.Real.Gamma y) := by
    rw [← h1]; field_simp
  rw [e1, mul_assoc, h2]
  field_simp
  linear_combination (-1 : ℝ) * hn1

/-- `log(1 + δ)` within `2δ²` of `δ`. -/
theorem log1p_near {δ : ℝ} (h : |δ| ≤ 1 / 2) : |_root_.Real.log (1 + δ) - δ| ≤ 2 * δ ^ 2 := by
  have h1 : |-δ| < 1 := by rw [abs_neg]; linarith only [h]
  have := _root_.Real.abs_log_sub_add_sum_range_le h1 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at this
  have h2 : |δ| ^ (1 + 1) / (1 - |δ|) ≤ 2 * δ ^ 2 := by
    rw [div_le_iff₀ (by linarith only [h]), show 1 + 1 = 2 by rfl, sq_abs]
    nlinarith only [h, sq_nonneg δ, abs_nonneg δ]
  rw [abs_sub_comm, show δ - _root_.Real.log (1 + δ) = -(-δ + _root_.Real.log (1 + δ)) by ring,
    abs_neg]
  linarith only [this, h2]

/-- **`log2 q1`**, normalized: `hn + ln` within `37·2^-69·|log2 q1|`, for `2^-12 ≤ q1 ≤ 2^53`. -/
theorem tgLq_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {q : Binary64} (fq : Fin64 q)
    (h1 : 1 / 2 ^ 12 ≤ val q) (h2 : val q ≤ 2 ^ 53) :
    Fin64 (tgLq nf L q).1 ∧ Fin64 (tgLq nf L q).2 ∧
      |val (tgLq nf L q).1 + val (tgLq nf L q).2 - _root_.Real.logb 2 (val q)| ≤
        37 / 2 ^ 69 * |_root_.Real.logb 2 (val q)| ∧
      |val (tgLq nf L q).2| ≤ 60 / 2 ^ 53 ∧ |val (tgLq nf L q).1| ≤ 55 := by
  have hpre := l64Pre_normal fq (le_trans (by norm_num) h1)
  obtain ⟨fr1, fr2, er, er2, hz⟩ := l64KerN_main nf hL fq (by linarith only [h1])
  rw [hpre.1, hpre.2] at fr1 fr2 er er2
  set Λ := _root_.Real.logb 2 (val q) with hΛ
  have hq0 : 0 < val q := by linarith only [h1]
  have hΛ1 : -12 ≤ Λ := by
    rw [hΛ, _root_.Real.le_logb_iff_rpow_le (by norm_num) hq0]; norm_num; linarith only [h1]
  have hΛ2 : Λ ≤ 53 := by
    rw [hΛ, _root_.Real.logb_le_iff_le_rpow (by norm_num) hq0]; norm_num; linarith only [h2]
  have hΛa : |Λ| ≤ 53 := abs_le.2 ⟨by linarith only [hΛ1], hΛ2⟩
  unfold tgLq
  dsimp only
  set r := l64KerN nf L q (d64 Mathri.Log2.w1024) with hr
  have hs1 := abs_le_of_sub er
  have hs2 := abs_sub_abs_le_abs_sub Λ (val r.1 + val r.2)
  rw [abs_sub_comm] at hs2
  have hz' : |val r.1 + val r.2| ≤ 54 := by
    have := mul_le_mul_of_nonneg_left hΛa (show (0 : ℝ) ≤ 37 / 2 ^ 69 by norm_num)
    linarith only [hs1, this, hΛa]
  rcases hz with h0 | h0
  · -- `q = 1`: both words are zero
    rw [h0, abs_zero, mul_zero] at er er2
    have z2 : val r.2 = 0 := abs_nonpos_iff.1 er2
    have z1 : val r.1 = 0 := by
      have := abs_nonpos_iff.1 er; rw [z2] at this; linarith only [this]
    have fs : Fin64 (r.1 + r.2) := add_fin fr1 fr2 (by rw [z1, z2]; norm_num)
    have vs : val (r.1 + r.2) = 0 := by
      rw [add_val fs, z1, z2, add_zero]; exact roundAt_of_onGrid onGrid_zero
    have fd : Fin64 (r.1 - (r.1 + r.2)) := sub_fin fr1 fs (by rw [z1, vs]; norm_num)
    have vd : val (r.1 - (r.1 + r.2)) = 0 := by
      rw [sub_val fd, z1, vs, sub_zero]; exact roundAt_of_onGrid onGrid_zero
    have fe : Fin64 ((r.1 - (r.1 + r.2)) + r.2) := add_fin fd fr2 (by rw [vd, z2]; norm_num)
    have ve : val ((r.1 - (r.1 + r.2)) + r.2) = 0 := by
      rw [add_val fe, vd, z2, add_zero]; exact roundAt_of_onGrid onGrid_zero
    refine ⟨fs, fe, ?_, by rw [ve]; norm_num, by rw [vs]; norm_num⟩
    rw [vs, ve, h0]; norm_num
  · have hr1 : |val r.2| ≤ |val r.1| := by
      have := abs_add_le (val r.1) (val r.2)
      linarith only [this, er2, hs2, er, h0, abs_nonneg Λ]
    have hr1' : 1 / 2 ^ 56 ≤ |val r.1| := by
      have := abs_add_le (val r.1) (val r.2)
      linarith only [this, er2, hs2, er, h0]
    obtain ⟨fs, vs, fe, ve⟩ := tg_f2s fr1 fr2 (by
      have := abs_add_le (val r.1 + val r.2) (-val r.2)
      rw [show val r.1 + val r.2 + -val r.2 = val r.1 by ring, abs_neg] at this
      linarith only [this, er2, hz', hΛa]) hr1 (le_trans (by norm_num) hr1')
    have he := rerr (val r.1 + val r.2)
    rw [← vs] at he
    refine ⟨fs, fe, by rw [ve]; simpa using er, ?_, ?_⟩
    · rw [ve, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [he, this]
    · have := abs_le_of_sub he
      have h3 := mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [this, hz', h3]

end Mathri.Tgamma
