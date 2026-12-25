/-
`log Φ` at the ends of its binary32 range: from `14.25` on (`top_real`), and from `-30` down
(`far_bounds`).
-/
module

public import Mathri.Special.LogNdtr.F32.P0.Far
import Mathri.Erf.F32.Poly
import Mathri.F64.ModeDiv
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F32 (inf32 ninf32 zero32)
open FloatLib.Floats.Formats.Flocq (bpow bpow_binaryRadix)

set_option exponentiation.threshold 2000

/-! ## The ends of the range -/

/-- **From `14.25` on**, `-2^-150 < log Φ(x) < 0`. -/
theorem top_real {x : ℝ} (hx : 57 / 4 ≤ x) : -(1 / 2 ^ 150) < logNdtrR x ∧ logNdtrR x < 0 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h22 : √2 ≤ 1.415 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [logNdtrR_pos]
  set T := x / √2 with hT
  have hT10 : 10 ≤ T := by rw [hT, le_div_iff₀ h2]; norm_num at h22 ⊢; linarith only [h22, hx]
  have hT0 : 0 < T := by linarith only [hT10]
  have hT2 : 3249 / 32 ≤ T ^ 2 := by
    rw [hT, div_pow, hsq]; nlinarith only [hx]
  have hpi : 1.77 ≤ √Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    have := Real.pi_gt_d2; norm_num at this ⊢; linarith only [this]
  -- erfc T = e^(-T²)·erfcx T ≤ e^(-T²)/(10·1.77)
  have hX : erfcx T ≤ 1 / 17 := by
    have h := mul_erfcx_le hT0.le
    have h3 : 1 / √Real.pi ≤ 1 / 1.77 := one_div_le_one_div_of_le (by norm_num) hpi
    have h4 := mul_le_mul_of_nonneg_right hT10 (erfcx_pos T).le
    have h5 : (1 : ℝ) / 1.77 ≤ 10 / 17 := by norm_num
    linarith only [h, h3, h4, h5]
  have e2 : erfc T = Real.exp (-T ^ 2) * erfcx T := by
    unfold erfcx; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h7 : (2.7182818 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]
  have hE : Real.exp (-T ^ 2) ≤ 1 / 2 ^ 146 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc (2 : ℝ) ^ 146 ≤ 2.7182818 ^ 101 * (1 + 17 / 32) := by norm_num
      _ ≤ Real.exp 1 ^ 101 * Real.exp (17 / 32) := by
          refine mul_le_mul (pow_le_pow_left₀ (by norm_num) h7 _) ?_ (by norm_num) (by positivity)
          have := Real.add_one_le_exp (17 / 32 : ℝ); linarith only [this]
      _ = Real.exp (3249 / 32) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
      _ ≤ _ := Real.exp_le_exp.2 hT2
  have hW0 := erfc_pos T
  have hW : erfc T ≤ 1 / 2 ^ 150 := by
    rw [e2]
    have := mul_le_mul hE hX (erfcx_pos T).le (by positivity)
    refine this.trans (by norm_num)
  have hW2 : erfc T / 2 ≤ 1 / 2 := by
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 := by norm_num
    linarith only [hW, this]
  have h1W : 0 < 1 - erfc T / 2 := by linarith only [hW2]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos h1W
    have e : (1 - erfc T / 2)⁻¹ < 1 + erfc T := by
      rw [inv_lt_iff_one_lt_mul₀ h1W]
      have h9 : erfc T ≤ 1 / 2 := hW.trans (by norm_num)
      nlinarith only [hW0, h9]
    linarith only [this, e, hW]
  · exact Real.log_neg h1W (by linarith only [hW0])

/-- `log Φ(-a)` against `-a²/2` for `30 ≤ a`. -/
theorem far_bounds {a : ℝ} (ha : 30 ≤ a) (hhi : a ≤ 2 ^ 65) :
    -(a ^ 2 / 2) - 100 ≤ logNdtrR (-a) ∧ logNdtrR (-a) ≤ -(a ^ 2 / 2) := by
  have ha0 : 0 < a := by linarith only [ha]
  have h := logNdtr_far ha
  set v := 1 / a ^ 2 with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 900 := by
    rw [hv]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [ha])
  have hG1 : 9 / 10 ≤ farG v := by
    unfold farG; have := sq_nonneg v; linarith only [this, hv1]
  have hG2 : farG v ≤ 1 := by
    unfold farG; have := mul_nonneg hv0.le (by linarith only [hv1] : 0 ≤ 1 - 3 * v)
    rw [pow_two]; linarith only [this]
  have hr0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hK0 : 1 / 3 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [one_div]
    refine inv_anti₀ hr0 ?_
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith only [this]
  have hK1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
  have hq0 : 0 < (√(2 * Real.pi))⁻¹ / a := by positivity
  have hq1 : (√(2 * Real.pi))⁻¹ / a ≤ 1 / 30 := by
    rw [div_le_iff₀ ha0]; linarith only [hK1, ha]
  have hq2 : 1 / 2 ^ 67 ≤ (√(2 * Real.pi))⁻¹ / a := by
    calc (1 : ℝ) / 2 ^ 67 ≤ 1 / 3 / 2 ^ 65 := by norm_num
      _ ≤ _ := div_le_div₀ (by linarith only [hK0]) hK0 ha0 hhi
  set q := (√(2 * Real.pi))⁻¹ / a * farG v with hq
  have hql : 1 / 2 ^ 70 ≤ q := by
    have := mul_le_mul hq2 hG1 (by norm_num) hq0.le
    refine le_trans ?_ this; norm_num
  have hqu : q ≤ 1 / 30 := by
    have := mul_le_mul hq1 hG2 (by linarith only [hG1]) (by norm_num); linarith only [this]
  have hqp : 0 < q := lt_of_lt_of_le (by positivity) hql
  have h70 := (abs_le.1 (log_mid hql (by linarith only [hqu]))).1
  have hneg : Real.log q ≤ -(1 / 2) := by
    have := Real.log_le_sub_one_of_pos hqp; linarith only [this, hqu]
  obtain ⟨h1, h3⟩ := abs_le.1 h
  norm_num at h1 h3
  constructor
  · linarith only [h1, h70]
  · linarith only [h3, hneg]

end Mathri.Special.LogNdtr
