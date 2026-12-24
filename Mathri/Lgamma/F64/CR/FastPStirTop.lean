/-
Stirling's series far out, and `log Γ` below the largest binary64 up to `lgammaTop`.
-/
module

public import Mathri.Lgamma.F64.CR.TMD
public import Mathri.Log2.F64.CR.AccKernel
public import Mathri.Real.Stirling
public import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Log2 (ln2H3 ln2_mem3)

set_option exponentiation.threshold 2000

/-- `log Γ(x) ≤ 2^1024 - 2^971 - 2^940` up to `lgammaTop`. -/
private theorem top_ok : (6567216112423335 : ℚ) * (1014 * ln2H3 +
    (Enclosure.logInterval (RationalInterval.point (6567216112423335 / 2 ^ 52)) 100).hi - 1) ≤
      2 ^ 62 - 2 ^ 9 - 1 := by
  decide +kernel

theorem stir_near {y : ℝ} (hy : 2 ≤ y) :
    |Real.log (Real.Gamma y) - Mathri.Real.stirMain y| ≤ 1 / 4 := by
  have hy0 : 0 < y := lt_of_lt_of_le two_pos hy
  have hE := Mathri.Real.abs_stirE_le hy0
  have hD : Mathri.Real.stirD ≤ 1 := by
    unfold Mathri.Real.stirD
    have h1 : (6 : ℝ) ≤ 2 * Real.pi := by
      have := Real.pi_gt_three; linarith only [this]
    have h2 : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    rw [div_le_one (by positivity)]
    have n : (4 : ℝ) * 5040 ≤ 6 ^ 8 := by norm_num
    exact n.trans h2
  have h7 : (128 : ℝ) ≤ y ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy 7
    norm_num at this
    exact this
  have h3 : (8 : ℝ) ≤ y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy 3
    norm_num at this
    exact this
  have hE1 : Mathri.Real.stirD / (7 * y ^ 7) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hD, h7]
  have hc : |Mathri.Real.stirCorr y| ≤ 1 / 10 := by
    unfold Mathri.Real.stirCorr
    have h5 : (32 : ℝ) ≤ y ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy 5
      norm_num at this
      exact this
    have a : 1 / (12 * y) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hy])
    have b : 1 / (360 * y ^ 3) ≤ 1 / 2880 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    have c : 1 / (1260 * y ^ 5) ≤ 1 / 40320 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h5])
    have d : 1 / (1680 * y ^ 7) ≤ 1 / 215040 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h7])
    have a0 : 0 ≤ 1 / (12 * y) := by positivity
    have b0 : 0 ≤ 1 / (360 * y ^ 3) := by positivity
    have c0 : 0 ≤ 1 / (1260 * y ^ 5) := by positivity
    have d0 : 0 ≤ 1 / (1680 * y ^ 7) := by positivity
    rw [abs_le]
    exact ⟨by linarith only [a0, b, c0, d], by linarith only [a, b0, c, d0]⟩
  have h := hE.trans hE1
  unfold Mathri.Real.stirE at h
  have t := abs_add_le (Real.log (Real.Gamma y) - Mathri.Real.stirMain y -
    Mathri.Real.stirCorr y) (Mathri.Real.stirCorr y)
  rw [sub_add_cancel] at t
  linarith only [t, h, hc]

theorem stir_far {y : ℝ} (hy : 2 ^ 52 ≤ y) :
    |Real.log (Real.Gamma y) - Mathri.Real.stirMain y| ≤ 1 / 2 ^ 50 := by
  have y1 : (1 : ℝ) ≤ y := le_trans (one_le_pow₀ (by norm_num)) hy
  have hy0 : 0 < y := lt_of_lt_of_le one_pos y1
  have hE := Mathri.Real.abs_stirE_le hy0
  have hD : Mathri.Real.stirD ≤ 1 := by
    unfold Mathri.Real.stirD
    have h1 : (6 : ℝ) ≤ 2 * Real.pi := by
      have := Real.pi_gt_three; linarith only [this]
    have h2 : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    rw [div_le_one (by positivity)]
    have n : (4 : ℝ) * 5040 ≤ 6 ^ 8 := by norm_num
    exact n.trans h2
  have le : ∀ (c : ℝ) (k : ℕ), 1 ≤ c → 1 ≤ k → 1 / (c * y ^ k) ≤ 1 / 2 ^ 52 := by
    intro c k hc hk
    refine one_div_le_one_div_of_le (by positivity) (hy.trans ?_)
    have a : y ≤ y ^ k := le_of_eq_of_le (pow_one y).symm (pow_le_pow_right₀ y1 hk)
    exact a.trans (le_mul_of_one_le_left (by positivity) hc)
  have h7 := le 7 7 (by norm_num) (by norm_num)
  have hE1 : Mathri.Real.stirD / (7 * y ^ 7) ≤ 1 / 2 ^ 52 :=
    (div_le_div_of_nonneg_right hD (by positivity)).trans h7
  have hc : |Mathri.Real.stirCorr y| ≤ 2 / 2 ^ 52 := by
    unfold Mathri.Real.stirCorr
    have a : 1 / (12 * y) ≤ 1 / 2 ^ 52 := by
      have := le 12 1 (by norm_num) le_rfl
      rwa [pow_one] at this
    have b := le 360 3 (by norm_num) (by norm_num)
    have c := le 1260 5 (by norm_num) (by norm_num)
    have d := le 1680 7 (by norm_num) (by norm_num)
    have a0 : 0 ≤ 1 / (12 * y) := by positivity
    have b0 : 0 ≤ 1 / (360 * y ^ 3) := by positivity
    have c0 : 0 ≤ 1 / (1260 * y ^ 5) := by positivity
    have d0 : 0 ≤ 1 / (1680 * y ^ 7) := by positivity
    have e : (2 : ℝ) / 2 ^ 52 = 1 / 2 ^ 52 + 1 / 2 ^ 52 := by ring
    rw [abs_le, e]
    exact ⟨by linarith only [a0, b, c0, d], by linarith only [a, b0, c, d0]⟩
  have h := hE.trans hE1
  unfold Mathri.Real.stirE at h
  have t := abs_add_le (Real.log (Real.Gamma y) - Mathri.Real.stirMain y -
    Mathri.Real.stirCorr y) (Mathri.Real.stirCorr y)
  rw [sub_add_cancel] at t
  have n : (1 : ℝ) / 2 ^ 52 + 2 / 2 ^ 52 ≤ 1 / 2 ^ 50 := by norm_num
  linarith only [t, h, hc, n]

private theorem log2pi : 0 ≤ Real.log (2 * Real.pi) / 2 ∧ Real.log (2 * Real.pi) / 2 ≤ 2 := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  refine ⟨div_nonneg (Real.log_nonneg (by linarith only [p3])) (by norm_num), ?_⟩
  have h : Real.log (2 * Real.pi) ≤ Real.log (2 ^ 3) :=
    Real.log_le_log (by positivity) (by norm_num; linarith only [p4])
  rw [Real.log_pow] at h
  have := Real.log_two_lt_d9
  push_cast at h
  linarith only [h, this]

/-- `x ≤ lgammaTop` keeps `log Γ(x)` below the largest binary64 minus one ulp. -/
theorem lg_le_max {x : ℝ} (h2 : 2 ≤ x) (hx : x ≤ Mathri.TMD.lgammaTop) :
    Real.log (Real.Gamma x) ≤ (2 ^ 62 - 2 ^ 9) * 2 ^ 962 - 2 ^ 961 := by
  set T : ℝ := 6567216112423335 * 2 ^ 962 with hT
  have eT : Mathri.TMD.lgammaTop = T := rfl
  rw [eT] at hx
  have T2 : 2 ≤ T := h2.trans hx
  have mono : Real.log (Real.Gamma x) ≤ Real.log (Real.Gamma T) := by
    refine Real.log_le_log (Real.Gamma_pos_of_pos (lt_of_lt_of_le two_pos h2)) ?_
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn h2 T2 hx
  have s := (abs_le.1 (stir_near T2)).2
  unfold Mathri.Real.stirMain at s
  set r : ℚ := 6567216112423335 / 2 ^ 52 with hr
  have hr0 : 0 < (RationalInterval.point r).lo := by
    show (0 : ℚ) < r; rw [hr]; positivity
  have hlog := (Enclosure.contains_logInterval hr0
    (RationalInterval.contains_point r) 100).2
  have hrR : (r : ℝ) = 6567216112423335 / 2 ^ 52 := by rw [hr]; push_cast; rfl
  have eT2 : T = (r : ℝ) * 2 ^ 1014 := by
    rw [hT, hrR, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add]
  have r0 : (0 : ℝ) < (r : ℝ) := by rw [hrR]; positivity
  have elog : Real.log T = Real.log (r : ℝ) + 1014 * Real.log 2 := by
    rw [eT2, Real.log_mul r0.ne' (by positivity), Real.log_pow]; norm_num
  set H : ℚ := (Enclosure.logInterval (RationalInterval.point r) 100).hi with hH
  have lT : Real.log T ≤ 1014 * (ln2H3 : ℝ) + (H : ℝ) := by
    rw [elog]
    have := mul_le_mul_of_nonneg_left ln2_mem3.2 (show (0 : ℝ) ≤ 1014 by norm_num)
    linarith only [this, hlog]
  have c := (Rat.cast_le (K := ℝ)).2 top_ok
  rw [← hr, ← hH] at c
  push_cast at c
  have T0 : (0 : ℝ) < T := lt_of_lt_of_le two_pos T2
  have l2p := log2pi
  have llow : 8 ≤ Real.log T := by
    have h : (2 : ℝ) ^ 1014 ≤ T := by
      rw [hT, show (2 : ℝ) ^ 1014 = 2 ^ 52 * 2 ^ 962 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at this
    have l2 := Real.log_two_gt_d9
    push_cast at this
    linarith only [this, l2]
  have m1 := mul_le_mul_of_nonneg_left (sub_le_sub_right lT 1) T0.le
  have m2 : T * (1014 * (ln2H3 : ℝ) + H - 1) ≤ (2 ^ 62 - 2 ^ 9 - 1) * 2 ^ 962 := by
    have m := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 2 ^ 962 by positivity)
    refine le_trans (le_of_eq ?_) m
    rw [hT]; ring
  have key : Real.log (Real.Gamma T) ≤ T * (Real.log T - 1) := by
    clear hx mono T2 eT2 hrR elog lT
    clear_value T
    clear hT eT m1 m2
    have e : (T - 1 / 2) * Real.log T - T + Real.log (2 * Real.pi) / 2 =
        T * (Real.log T - 1) - Real.log T / 2 + Real.log (2 * Real.pi) / 2 := by ring
    linarith only [s, e, llow, l2p.2]
  have big : (2 : ℝ) ^ 961 ≤ 2 ^ 962 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e : ((2 : ℝ) ^ 62 - 2 ^ 9 - 1) * 2 ^ 962 = (2 ^ 62 - 2 ^ 9) * 2 ^ 962 - 2 ^ 962 := by ring
  have h := mono.trans (key.trans (m1.trans m2))
  rw [e] at h
  exact h.trans (sub_le_sub_left big _)

end Mathri.Lgamma
