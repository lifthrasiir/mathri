/-
`lgamma` from `184` up: `lgBig` is faithful wherever `Φ` is within `2^-46` of the target
(`lgBig_close`); for positive `x` (`lgBig_pos`).
-/
module

public import Mathri.Lgamma.F64.Big
public import Mathri.Lgamma.Spec
public import Mathri.Pow.Spec
import Mathri.Lgamma.F64.BigOps
import Mathri.Lgamma.F64.LnK
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.EFT
import Mathri.Real.Stirling
import Mathri.Real.Log2Pi
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Pow (Close64 infOf64 max64)

set_option exponentiation.threshold 2000

private theorem max64_eq : max64 = (Model.posMaxFinite fmt).toReal := by
  rw [Mathri.Pow.max64_def, posMax_eq, show (971 : ℤ) = ((971 : ℕ) : ℤ) from rfl, zpow_natCast,
    show 1024 = 53 + 971 from rfl, pow_add]
  generalize (2 : ℝ) ^ 971 = c
  norm_num; ring

/-- **Finishing**: `RN(a + b)·2^-k` is faithful to `F` when `a + b` is within `2^-54` of
`2^k·F`. -/
theorem bg_finish {a b Q : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fQ : Fin64 Q) {k : ℤ}
    (hk : k = 0 ∨ k = -520) (vQ : val Q = 2 ^ (-k)) (hab : |val a| + |val b| ≤ 2 ^ 600) {F : ℝ}
    (hF : 1 ≤ F) (h : |val a + val b - 2 ^ k * F| ≤ 2 ^ k * F / 2 ^ 54) :
    Close64 ((a + b) * Q) F 0 := by
  have hp0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hpm : (1 : ℝ) / 2 ^ 520 ≤ 2 ^ k := by rcases hk with rfl | rfl <;> norm_num
  have hF0 : 0 < 2 ^ k * F := by positivity
  have fz : Fin64 (a + b) := add_fin fa fb (by
    have := abs_add_le (val a) (val b)
    have : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  have ez : |val (a + b) - 2 ^ k * F| ≤ ulp (2 ^ k * F) := by
    rw [add_val fz]; exact rn_faith (by rw [abs_of_pos hF0]; exact h)
  have hu : ulp (2 ^ k * F) ≤ 2 ^ k * F / 2 ^ 52 := by
    obtain ⟨E, hE1, hE2⟩ := exists_binade hF0.ne'
    rw [abs_of_pos hF0] at hE1 hE2
    have hE : -1021 ≤ E + 1 := by
      have : (2 : ℝ) ^ (-520 : ℤ) < 2 ^ (E + 1) := by
        have : (2 : ℝ) ^ (-520 : ℤ) ≤ 2 ^ k * F := by
          have := mul_le_mul hpm hF (by norm_num) hp0.le
          rw [mul_one] at this; exact le_trans (by norm_num) this
        linarith only [this, hE2]
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have := ulp_le_of_lt hF0.ne' hE (by rw [abs_of_pos hF0]; exact hE2)
    have e : (2 : ℝ) ^ (E + 1 - 53) = 2 ^ E / 2 ^ 52 := by
      rw [show E + 1 - 53 = E - 52 by ring, zpow_sub₀ (by norm_num)]; norm_num
    rw [e] at this
    linarith only [this, hE1]
  have ez' := abs_le.1 ez
  set v := val (a + b) with hv
  have hpF : (1 : ℝ) / 2 ^ 520 ≤ 2 ^ k * F := by
    have := mul_le_mul hpm hF (by norm_num) hp0.le; rwa [mul_one] at this
  have hv1 : 2 ^ k * F / 2 ≤ v := by linarith only [ez'.1, hu, hF0]
  have hq0 : (0 : ℝ) < 2 ^ (-k) := two_zpow_pos _
  have hpq : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hFq : 2 ^ k * F * 2 ^ (-k) = F := by
    rw [mul_comm, ← mul_assoc, mul_comm (2 ^ (-k) : ℝ), hpq, one_mul]
  have hv2 : F / 2 ≤ v * 2 ^ (-k) := by
    have := mul_le_mul_of_nonneg_right hv1 hq0.le
    rw [div_mul_eq_mul_div, hFq] at this; exact this
  have m1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 521 := by norm_num
  have m2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by norm_num
  have hv0 : 0 < v := by linarith only [hv1, hF0]
  have hul := ulp_mul_two_zpow (-k) (v := 2 ^ k * F) (by rw [abs_of_pos hF0]; exact m1.trans (by linarith only [hpF]))
    (by rw [hFq, abs_of_pos (by linarith only [hF])]; exact m2.trans (by linarith only [hF]))
  rw [hFq] at hul
  have hd : |v * 2 ^ (-k) - F| ≤ ulp F := by
    have e : v * 2 ^ (-k) - F = (v - 2 ^ k * F) * 2 ^ (-k) := by rw [sub_mul, hFq]
    rw [hul, e, abs_mul, abs_of_pos hq0]
    exact mul_le_mul_of_nonneg_right ez hq0.le
  have hF0' : 0 < F := by linarith only [hF]
  rcases mul_ovf fz fQ (by rw [vQ]; positivity) with ⟨f, e⟩ | ⟨e, gt⟩
  · left
    refine ⟨f, ?_⟩
    rw [e, vQ, roundAt_mul_two_zpow (-k) (by rw [abs_of_pos hv0]; exact m1.trans (by linarith only [hv1, hpF]))
      (by rw [abs_of_pos (by positivity)]; exact m2.trans (by linarith only [hv2, hF])),
      roundAt_of_onGrid (onGrid_val fz), zpow_zero, one_mul]
    exact hd
  · right
    refine ⟨?_, ?_⟩
    · rw [e]; unfold infOf64; rw [ite_eq_right (not_lt.2 hF0'.le)]
    · rw [max64_eq, abs_of_pos hF0', zpow_zero, one_mul]
      rw [vQ] at gt
      linarith only [gt, (abs_le.1 hd).2]

/-- `lgBig` is faithful to any `F` within `2^-46` of `Φ`. -/
theorem lgBig_close (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (neg : Bool) {y E : Binary64}
    (fy : Fin64 y) (fE : Fin64 E) (h1 : 184 ≤ val y) (h2 : val y < 2 ^ 1015) (hE : |val E| ≤ 32)
    {F : ℝ} (hF : |bgPhi neg (val y) (val E) - F| ≤ 1 / 2 ^ 46) :
    Close64 (lgBig nf L neg y E) F 0 := by
  obtain ⟨k, hk, fQ, vQ, a, b, eq, fa, fb, hab, err, Φ1⟩ := lgBigZ_spec nf hL neg fy fE h1 h2 hE
  have l5 : 5 ≤ Real.log (val y) := by
    rw [Real.le_log_iff_exp_le (by linarith only [h1])]
    have he := Real.exp_one_lt_d9
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h5 : Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he.le 5
    have h5' : (2.7182818286 : ℝ) ^ 5 ≤ 184 := by norm_num
    linarith only [h5, h5', h1]
  have hF' := abs_le.1 hF
  have hF1 : 699 ≤ F := by linarith only [hF'.2, Φ1, l5]
  unfold lgBig
  rw [eq]
  refine bg_finish fa fb fQ hk vQ hab (by linarith only [hF1]) ?_
  have hp0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have k1 := mul_le_mul_of_nonneg_left hF'.1 hp0.le
  have k2 := mul_le_mul_of_nonneg_left hF'.2 hp0.le
  have k3 := mul_le_mul_of_nonneg_left hF1 hp0.le
  have e := abs_le.1 err
  rw [abs_le]; constructor <;> nlinarith only [e.1, e.2, k1, k2, k3, hp0]

theorem zero_c : Fin64 (f64w 0) ∧ val (f64w 0) = ((0 : ℚ) : ℝ) := of_decodes (by decide +kernel)

/-- Stirling's series to `2^-47.8` from `184` on. -/
theorem bg_stir {Y : ℝ} (hY : 184 ≤ Y) :
    |bgPhi false Y 0 - lgam Y| ≤ 5 / 2 ^ 50 := by
  have hY0 : 0 < Y := by linarith only [hY]
  have hG : 0 < Real.Gamma Y := Real.Gamma_pos_of_pos hY0
  have hl : lgam Y = Mathri.Real.stirMain Y + Mathri.Real.stirCorr Y + Mathri.Real.stirE Y := by
    unfold lgam Mathri.Real.stirE; rw [abs_of_pos hG]; ring
  have hE := Mathri.Real.abs_stirE_le hY0
  have hD : Mathri.Real.stirD ≤ 1 := by
    unfold Mathri.Real.stirD
    have : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.pi_gt_three]) 8
    rw [div_le_one (by positivity)]; linarith only [this]
  have hY7 : (184 : ℝ) ^ 7 ≤ Y ^ 7 := pow_le_pow_left₀ (by norm_num) hY 7
  have hY5 : (184 : ℝ) ^ 5 ≤ Y ^ 5 := pow_le_pow_left₀ (by norm_num) hY 5
  have hE' : |Mathri.Real.stirE Y| ≤ 1 / 2 ^ 55 := by
    refine hE.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 55 ≤ 7 * 184 ^ 7 := by norm_num
    linarith only [hD, hY7, this]
  have t5 : 1 / (1260 * Y ^ 5) ≤ 1 / (1260 * 184 ^ 5) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hY5])
  have t7 : 0 ≤ 1 / (1680 * Y ^ 7) := by positivity
  have t7' : 1 / (1680 * Y ^ 7) ≤ 1 / (1260 * Y ^ 5) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : Y ^ 5 ≤ Y ^ 7 := pow_le_pow_right₀ (by linarith only [hY]) (by norm_num)
    nlinarith only [this, hY5]
  obtain ⟨c1, c2⟩ := Mathri.Real.log_two_pi_mem
  have vC := c0_val
  push_cast at vC
  rw [hl]
  unfold bgPhi Mathri.Real.stirMain Mathri.Real.stirCorr bgS
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vC]
  have e := abs_le.1 hE'
  rw [abs_le]; constructor <;> linarith only [c1, c2, t5, t7, t7', e.1, e.2]

/-- **From `184` up**: `lgBig(y)` with `E = +0` is faithful to `lgam y`. -/
theorem lgBig_pos (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {y : Binary64}
    (fy : Fin64 y) (h1 : 184 ≤ val y) (h2 : val y < 2 ^ 1015) :
    Close64 (lgBig nf L false y (f64w 0)) (lgam (val y)) 0 := by
  obtain ⟨fz, vz⟩ := zero_c
  push_cast at vz
  refine lgBig_close nf hL false fy fz h1 h2 (by rw [vz]; norm_num) ?_
  rw [vz]; exact (bg_stir h1).trans (by norm_num)

end Mathri.Lgamma
