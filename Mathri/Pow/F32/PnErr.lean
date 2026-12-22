/-
The error of the binary32 powers within `2^N` ulp (`Mathri.Pow.pzG`) on real numbers.

* `pz_realT`: from `L` within `ρ·|log2 X|` of `log2 X`, `T` within `τ·|Y·L|` of `Y·L`, `|T| < 125`,
  and `E` within `ε·2^T` of `2^T`: `E` is within `(ε·(1 + a + a²) + a + a²)·X^Y` of `X^Y`, with
  `a ≥ log 2·126·(ρ + τ)`. The error of `log2` is multiplied by `|Y·log2 X| < 126`. `pz_real` is
  the case of one binary32 rounding, `τ = 2^-24`; `Mathri.Rootn` and `Mathri.Compoundn` have
  further roundings in `Y`.
* `ulp_le_rel32`: above the least normal, an ulp is at most `2^-23` of the value.
* `abs_log_ne_one32`: a positive binary32 other than `1` has `|log x| ≥ 2^-25`.
-/
module

public import Mathri.F32.Grid
public import Mathri.Log2.F32.P1.Err
public import Mathri.Log2.F32.P1.Kernel
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- **Above the least normal**, an ulp is at most `2^-23·|v|`. -/
theorem ulp_le_rel32 {v : ℝ} (hv : (2 : ℝ) ^ (-126 : ℤ) ≤ |v|) :
    Mathri.F32.ulp v ≤ 2 ^ (-23 : ℤ) * |v| := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h, abs_zero] at hv; exact absurd hv (not_le.2 (by positivity))
  unfold Mathri.F32.ulp Model.ulpAt
  rw [Formats.Flocq.ulp.of_ne_zero _ _ _ hv0]
  unfold cexp Model.fexpOf fltExp
  have hm := abs_lt_bpow_magnitude binaryRadix v
  have hm1 := bpow_magnitude_sub_one_le binaryRadix v hv0
  set M := magnitude binaryRadix v
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub] at hm hm1 ⊢
  push_cast at hm hm1 ⊢
  have hM : -126 < M := by
    by_contra h
    have : (2 : ℝ) ^ M ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [hm, hv, this]
  rw [max_eq_left (by omega), show M - 24 = -23 + (M - 1) by ring, zpow_add₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left hm1 (by positivity)

/-- **A positive binary32 other than `1`** is far enough from it: `|log x| ≥ 2^-25`. -/
theorem abs_log_ne_one32 {x : Binary32} (hf : Fin32 x) (h0 : 0 < val x) (h1 : val x ≠ 1) :
    1 / 2 ^ 25 ≤ |Real.log (val x)| := by
  by_cases hn : |val x - 1| ≤ 5 / 256
  · have hg := Mathri.Log2.near1_grid32 (onGrid_val hf) (hn.trans (by norm_num)) h1
    have := Mathri.Log2.abs_log_one_add_ge32 (w := val x - 1) hn
    rw [show 1 + (val x - 1) = val x by ring] at this
    linarith only [this, hg]
  · have hfar : val x ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ val x := by
      rw [not_le, lt_abs] at hn
      rcases hn with h | h
      · right; linarith only [h]
      · left; linarith only [h]
    have := Mathri.Log2.abs_log_far32 h0 hfar
    linarith only [this]

/-- `|exp d - 1| ≤ a + a²` for `|d| ≤ a ≤ 1`. -/
private theorem exp_sub_one_le {d a : ℝ} (hd : |d| ≤ a) (ha : a ≤ 1) :
    |Real.exp d - 1| ≤ a + a ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (hd.trans ha)
  have h2 : d ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg d) hd 2
  have := abs_sub_le (Real.exp d - 1) d 0
  simp only [sub_zero] at this
  linarith only [this, h, h2, hd]

/-- `|Y·L| ≤ 125.2` from `|T| < 125` and the rounding of `T`, within `τ ≤ 2^-10` of `Y·L`. -/
private theorem pz_yl {T YL τ : ℝ} (hτ : τ ≤ 1 / 2 ^ 10)
    (hT : |T - YL| ≤ τ * |YL| + 1 / 2 ^ 150) (h125 : |T| < 125) : |YL| ≤ 1252 / 10 := by
  have := abs_sub_abs_le_abs_sub YL T
  rw [abs_sub_comm] at this
  nlinarith only [this, hT, h125, abs_nonneg YL, hτ]

/-- `|Y·log2 X| ≤ 126`, and `T` within `126·(ρ + τ)` of `Y·log2 X`. -/
private theorem pz_t {Y L lx T ρ τ : ℝ} (hL : |L - lx| ≤ ρ * |lx|) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2 ^ 10) (hτ1 : 1 / 2 ^ 24 ≤ τ) (hτ : τ ≤ 1 / 2 ^ 10)
    (hT : |T - Y * L| ≤ τ * |Y * L| + 1 / 2 ^ 150) (h125 : |T| < 125) :
    |T - Y * lx| ≤ 126 * (ρ + τ) := by
  have hyl := pz_yl hτ hT h125
  have hd : |Y * L - Y * lx| ≤ ρ * |Y * lx| := by
    rw [← mul_sub, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left hL (abs_nonneg Y)
    linarith only [this, show |Y| * (ρ * |lx|) = ρ * (|Y| * |lx|) by ring]
  have h1 : |Y * lx| ≤ |Y * L| + ρ * |Y * lx| := by
    have := abs_sub_abs_le_abs_sub (Y * lx) (Y * L)
    rw [abs_sub_comm] at this
    linarith only [this, hd]
  have hylx : |Y * lx| ≤ 126 := by
    have : (1 - ρ) * |Y * lx| ≤ 1252 / 10 := by linarith only [h1, hyl]
    nlinarith only [this, hρ, abs_nonneg (Y * lx)]
  have := abs_sub_le T (Y * L) (Y * lx)
  have h2 : ρ * |Y * lx| ≤ ρ * 126 := mul_le_mul_of_nonneg_left hylx hρ0
  have h3 : τ * |Y * L| ≤ τ * (1252 / 10) := mul_le_mul_of_nonneg_left hyl (by linarith only [hτ1])
  have h4 : (1 : ℝ) / 2 ^ 150 ≤ 4 / 5 * τ := by
    have : (1 : ℝ) / 2 ^ 150 ≤ 4 / 5 * (1 / 2 ^ 24) := by norm_num
    linarith only [this, hτ1]
  linarith only [this, hT, hd, h2, h3, h4]

/-- **The error of the power** on real numbers. -/
theorem pz_realT {X Y L T E ρ ε τ a : ℝ} (hX : 0 < X)
    (hL : |L - Real.log X / Real.log 2| ≤ ρ * |Real.log X / Real.log 2|) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2 ^ 10) (hτ1 : 1 / 2 ^ 24 ≤ τ) (hτ : τ ≤ 1 / 2 ^ 10)
    (hT : |T - Y * L| ≤ τ * |Y * L| + 1 / 2 ^ 150) (h125 : |T| < 125) (hE : |E - (2 : ℝ) ^ T| ≤ ε * (2 : ℝ) ^ T) (hε : 0 ≤ ε)
    (ha : 6931472 / 10 ^ 7 * (126 * (ρ + τ)) ≤ a) (ha1 : a ≤ 1) :
    |E - X ^ Y| ≤ (ε * (1 + a + a ^ 2) + a + a ^ 2) * X ^ Y := by
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := pz_t hL hρ0 hρ hτ1 hτ hT h125
  set lx := Real.log X / Real.log 2 with hlx
  set d := Real.log 2 * T - Real.log X * Y with hdd
  have hd : d = Real.log 2 * (T - Y * lx) := by
    rw [hdd, hlx]; field_simp
  have hda : |d| ≤ a := by
    rw [hd, abs_mul, abs_of_pos hL2]
    have := mul_le_mul_of_nonneg_left ht hL2.le
    have h2 : Real.log 2 * (126 * (ρ + τ)) ≤ 6931472 / 10 ^ 7 * (126 * (ρ + τ)) :=
      mul_le_mul_of_nonneg_right (by norm_num at hl2 ⊢; linarith only [hl2]) (by positivity)
    linarith only [this, h2, ha]
  have hP : X ^ Y = Real.exp (Real.log X * Y) := Real.rpow_def_of_pos hX Y
  have h2T : (2 : ℝ) ^ T = Real.exp (Real.log 2 * T) := Real.rpow_def_of_pos (by norm_num) T
  have hP0 : 0 < X ^ Y := Real.rpow_pos_of_pos hX Y
  have hsplit : (2 : ℝ) ^ T = X ^ Y * Real.exp d := by
    rw [h2T, hP, ← Real.exp_add]; congr 1; rw [hdd]; ring
  have he := exp_sub_one_le hda ha1
  have hdiff : |(2 : ℝ) ^ T - X ^ Y| ≤ X ^ Y * (a + a ^ 2) := by
    rw [hsplit, show X ^ Y * Real.exp d - X ^ Y = X ^ Y * (Real.exp d - 1) by ring, abs_mul,
      abs_of_pos hP0]
    exact mul_le_mul_of_nonneg_left he hP0.le
  have h2le : (2 : ℝ) ^ T ≤ X ^ Y * (1 + a + a ^ 2) := by
    have := (abs_le.1 hdiff).2
    linarith only [this]
  have := abs_sub_le E ((2 : ℝ) ^ T) (X ^ Y)
  have hεT : ε * (2 : ℝ) ^ T ≤ ε * (X ^ Y * (1 + a + a ^ 2)) := mul_le_mul_of_nonneg_left h2le hε
  nlinarith only [this, hE, hεT, hdiff]

/-- **The error of the power** on real numbers, with `T` within `1/2^24`. -/
theorem pz_real {X Y L T E ρ ε a : ℝ} (hX : 0 < X)
    (hL : |L - Real.log X / Real.log 2| ≤ ρ * |Real.log X / Real.log 2|) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2 ^ 10) (hT : |T - Y * L| ≤ 1 / 2 ^ 24 * |Y * L| + 1 / 2 ^ 150)
    (h125 : |T| < 125) (hE : |E - (2 : ℝ) ^ T| ≤ ε * (2 : ℝ) ^ T) (hε : 0 ≤ ε)
    (ha : 6931472 / 10 ^ 7 * (126 * (ρ + 1 / 2 ^ 24)) ≤ a) (ha1 : a ≤ 1) :
    |E - X ^ Y| ≤ (ε * (1 + a + a ^ 2) + a + a ^ 2) * X ^ Y :=
  pz_realT hX hL hρ0 hρ le_rfl (by norm_num) hT h125 hE hε ha ha1

end Mathri.Pow
