/-
The error of `Mathri.Lgamma.lgBigZ`: `z = ph + r` within `2^-55·P·Φ` of `P·Φ` (`lgBigZ_spec`),
`Φ ≥ 140·log y`.
-/
module

public import Mathri.Lgamma.F64.BigFn
import Mathri.Lgamma.F64.BigOps
import Mathri.Tgamma.F64.DD
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow (pdTP)
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Tgamma (wHalf64 rerr tg_consts)

set_option exponentiation.threshold 2000

/-- `σ`. -/
def bgS (neg : Bool) : ℝ := if neg then 1 else -1

/-- `Φ = (y + σ/2)·log y - y + C0 + 1/(12y) - 1/(360y³) + E`. -/
noncomputable def bgPhi (neg : Bool) (Y E : ℝ) : ℝ :=
  (Y + bgS neg / 2) * Real.log Y - Y + val (f64w wBgC0) + (1 / (12 * Y) - 1 / (360 * Y ^ 3)) + E

theorem c0_val : val (f64w wBgC0) = ((8277062471433908 / 2 ^ 53 : ℚ) : ℝ) := bg_consts.2.2.2.2.1.2

private theorem bgH_spec (neg : Bool) : Fin64 (bgH neg) ∧ val (bgH neg) = bgS neg / 2 := by
  obtain ⟨-, -, -, ⟨fm, vm⟩, -⟩ := bg_consts
  obtain ⟨-, -, -, ⟨fh, vh⟩⟩ := tg_consts
  cases neg
  · simp only [bgH, bgS, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fm, by rw [vm]; norm_num⟩
  · simp only [bgH, bgS, ↓reduceIte]
    exact ⟨fh, by rw [vh]; norm_num⟩

/-- `±L/2` is exact for `4 ≤ L`. -/
private theorem half_exact {h L : Binary64} (fh : Fin64 h) (fL : Fin64 L) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hv : val h = σ / 2) (h4 : 4 ≤ val L) (h1 : val L ≤ 1000) :
    Fin64 (h * L) ∧ val (h * L) = σ / 2 * val L := by
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e : val h * val L = (σ * val L) * 2 ^ (-1 : ℤ) := by rw [hv]; ring
  have a1 : |σ * val L| = val L := by rw [abs_mul, hσa, one_mul, abs_of_pos (by linarith only [h4])]
  have f : Fin64 (h * L) := mul_fin fh fL (by
    rw [e, abs_mul, a1, abs_of_pos (two_zpow_pos _)]
    have : (1000 : ℝ) * 2 ^ (-1 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    nlinarith only [this, h1, two_zpow_pos (-1 : ℤ)])
  refine ⟨f, ?_⟩
  have g : OnGrid (σ * val L) := by
    rcases hσ with rfl | rfl
    · rw [one_mul]; exact onGrid_val fL
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val fL)
  have k1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |σ * val L| := by
    rw [a1]; have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 4 := by norm_num
    linarith only [this, h4]
  have k2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |σ * val L * 2 ^ (-1 : ℤ)| := by
    rw [abs_mul, a1, abs_of_pos (two_zpow_pos _), show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 := by norm_num
    linarith only [this, h4]
  rw [mul_val f, e, roundAt_mul_two_zpow (-1) k1 k2, roundAt_of_onGrid g]
  rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; ring

/-- `log y` from `5` to `704` on `[184, 2^1015]`. -/
private theorem log_range {Y : ℝ} (h1 : 184 ≤ Y) (h2 : Y ≤ 2 ^ 1015) :
    5 ≤ Real.log Y ∧ Real.log Y ≤ 704 := by
  have hY0 : 0 < Y := by linarith only [h1]
  constructor
  · rw [Real.le_log_iff_exp_le hY0]
    have he := Real.exp_one_lt_d9
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h5 : Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he.le 5
    have h5' : (2.7182818286 : ℝ) ^ 5 ≤ 184 := by norm_num
    linarith only [h5, h5', h1]
  · have := Real.log_le_log hY0 h2
    rw [Real.log_pow] at this
    have hl := Real.log_two_lt_d9
    norm_num at this hl; linarith only [this, hl]

/-- `Φ ≥ 140·log y` and `y·log y ≤ 1.32·Φ`. -/
theorem bgPhi_lb (neg : Bool) {Y E : ℝ} (h1 : 184 ≤ Y) (h2 : Y ≤ 2 ^ 1015) (hE : |E| ≤ 32) :
    140 * Real.log Y ≤ bgPhi neg Y E ∧ Y * Real.log Y ≤ 132 / 100 * bgPhi neg Y E ∧
      bgPhi neg Y E ≤ 2 * (Y * Real.log Y) := by
  obtain ⟨l1, l2⟩ := log_range h1 h2
  have hY0 : 0 < Y := by linarith only [h1]
  have hs : bgS neg = 1 ∨ bgS neg = -1 := by unfold bgS; cases neg <;> simp
  have hc : 0 ≤ 1 / (12 * Y) - 1 / (360 * Y ^ 3) ∧ 1 / (12 * Y) - 1 / (360 * Y ^ 3) ≤ 1 := by
    have hY2 : 1 ≤ Y ^ 2 := by nlinarith only [h1]
    have a : 1 / (360 * Y ^ 3) ≤ 1 / (12 * Y) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hY2 hY0.le
      nlinarith only [this, hY0]
    have b : 1 / (12 * Y) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [h1]
    have c : 0 ≤ 1 / (360 * Y ^ 3) := by positivity
    constructor <;> linarith only [a, b, c]
  have hC := c0_val
  have hE' := abs_le.1 hE
  have kY : 5 * Y ≤ Y * Real.log Y := by nlinarith only [l1, hY0]
  have kL : 184 * Real.log Y ≤ Y * Real.log Y := by nlinarith only [l1, h1]
  unfold bgPhi
  push_cast at hC
  rcases hs with hs | hs <;> rw [hs] <;> refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith only [kY, kL, hC, hE'.1, hE'.2, hc.1, hc.2, l1, l2, h1]

set_option maxHeartbeats 800000 in
/-- **The core**: `lgBigZ = ph + r`, within `2^-55·P·Φ` of `P·Φ`, `P = 2^k`. -/
theorem lgBigZ_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (neg : Bool) {y E : Binary64}
    (fy : Fin64 y) (fE : Fin64 E) (h1 : 184 ≤ val y) (h2 : val y < 2 ^ 1015) (hE : |val E| ≤ 32) :
    ∃ k : ℤ, (k = 0 ∨ k = -520) ∧ Fin64 (bgQ y) ∧ val (bgQ y) = 2 ^ (-k) ∧
      ∃ a b : Binary64, lgBigZ nf L neg y E = a + b ∧ Fin64 a ∧ Fin64 b ∧
        |val a| + |val b| ≤ 2 ^ 600 ∧
        |val a + val b - 2 ^ k * bgPhi neg (val y) (val E)| ≤
          2 ^ k * bgPhi neg (val y) (val E) / 2 ^ 55 ∧
        140 * Real.log (val y) ≤ bgPhi neg (val y) (val E) := by
  obtain ⟨k, hk, fP, vP, fQ, vQ, hs1, hs2⟩ := bgP_spec fy h1 h2
  refine ⟨k, hk, fQ, vQ, ?_⟩
  obtain ⟨l1, l2⟩ := log_range h1 h2.le
  obtain ⟨Φ1, Φ2, Φ3⟩ := bgPhi_lb neg h1 h2.le hE
  have hp0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hp1 : (2 : ℝ) ^ k ≤ 1 := by rcases hk with rfl | rfl <;> norm_num
  have hpm : (1 : ℝ) / 2 ^ 520 ≤ 2 ^ k := by rcases hk with rfl | rfl <;> norm_num
  have hY0 : 0 < val y := by linarith only [h1]
  obtain ⟨fH, fLo, eL, bLo, bH, -⟩ := lnK_spec nf hL fy hY0 (by linarith only [h1] : val y ≠ 1)
  rw [abs_of_pos (by linarith only [l1] : (0 : ℝ) < Real.log (val y))] at eL bLo bH
  obtain ⟨fh, vh⟩ := bgH_spec neg
  obtain ⟨fc, ec, bc⟩ := bgC_spec fy h1
  obtain ⟨fC0, -⟩ := bg_consts.2.2.2.2.1
  have vC0 := c0_val
  push_cast at vC0
  have hσ : bgS neg = 1 ∨ bgS neg = -1 := by unfold bgS; cases neg <;> simp
  have hσa : |bgS neg| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  unfold lgBigZ
  dsimp only
  set P := bgP y with hPd
  set Lr := lnK nf L y with hLr
  have eL' := abs_le.1 eL
  have bLo' := abs_le.1 bLo
  have hLh1 : Real.log (val y) * (1 - 1 / 2 ^ 9) ≤ val Lr.1 := by linarith only [eL'.1, bLo'.2, l1]
  have hLh2 : val Lr.1 ≤ Real.log (val y) * (1 + 1 / 2 ^ 9) := by linarith only [eL'.2, bLo'.1, l1]
  -- s = y·P
  have hYp1 : 1 / 2 ^ 20 ≤ (val y) * (2 : ℝ) ^ k := hs1
  have hYp2 : (val y) * (2 : ℝ) ^ k ≤ 2 ^ 500 := hs2
  obtain ⟨fs, vs⟩ := scale_exact fy fP vP (by rw [abs_of_pos hY0]; linarith only [h1, (show
      (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 by norm_num)])
    (by rw [abs_of_pos (by positivity)]
        exact (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 20 by norm_num).trans hYp1)
    (by rw [abs_of_pos (by positivity)]; linarith only [hYp2])
  set s := y * P with hsd
  have hYpℒ : 5 * ((val y) * (2 : ℝ) ^ k) ≤ (val y) * (2 : ℝ) ^ k * Real.log (val y) := by
    have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ (val y) * (2 : ℝ) ^ k)
    linarith only [this]
  have hYpℒ2 : (val y) * (2 : ℝ) ^ k * Real.log (val y) ≤ 2 ^ 500 * 704 :=
    mul_le_mul hYp2 l2 (by linarith only [l1]) (by norm_num)
  -- D = val Lr.1 - 1
  obtain ⟨fD, vD⟩ := sub_one_exact fH (by linarith only [hLh1, l1]) (by linarith only [hLh2, l2])
  set D := Lr.1 - f64w wOne64 with hDd
  -- ph, pl
  obtain ⟨fph, fpl, vpl⟩ := tpW nf fs fD (by rw [vs, abs_of_pos (by positivity)]; linarith only
      [hYp1, (show (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 20 by norm_num)])
    (by rw [vs, abs_of_pos (by positivity)]; exact hYp2)
    (by rw [vD, abs_of_pos (by linarith only [hLh1, l1])]; linarith only [hLh1, l1])
    (by rw [vD, abs_of_pos (by linarith only [hLh1, l1])]; linarith only [hLh2, l2])
  set ph := s * D with hphd
  set pl := pdTP nf s D ph with hpld
  have eph := rerr (val s * val D)
  rw [← mul_val fph, vs, vD] at eph
  have hYpL : 0 ≤ (val y) * (2 : ℝ) ^ k * (val Lr.1 - 1) := by
    have : 0 ≤ val Lr.1 - 1 := by linarith only [hLh1, l1]
    positivity
  rw [abs_of_nonneg hYpL] at eph
  have kYL : (val y) * (2 : ℝ) ^ k * (val Lr.1 - 1) ≤ (val y) * (2 : ℝ) ^ k * (Real.log (val y) * (1 + 1 / 2 ^ 9)) := by
    have := mul_le_mul_of_nonneg_left hLh2 (by positivity : (0 : ℝ) ≤ (val y) * (2 : ℝ) ^ k)
    linarith only [this, hYp1]
  have bph : |val ph| ≤ 2 * ((val y) * (2 : ℝ) ^ k * Real.log (val y)) := by
    rw [abs_le] at eph ⊢; constructor <;> linarith only [eph.1, eph.2, kYL, hYpL, hYpℒ, hYp1]
  have bpl : |val pl| ≤ (val y) * (2 : ℝ) ^ k * Real.log (val y) / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [vpl, vs, vD, abs_sub_comm]; linarith only [eph, kYL, hYpℒ, hYp1]
  -- h·P
  obtain ⟨fhP, vhP⟩ := scale_exact fh fP vP
    (by rw [vh, abs_div, hσa]; norm_num)
    (by
      rw [vh, abs_mul, abs_div, hσa, abs_of_pos hp0]
      linarith only [hpm, (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 / 2 ^ 520 by norm_num)])
    (by rw [vh, abs_mul, abs_div, hσa, abs_of_pos hp0]; linarith only [hp1])
  set hP := bgH neg * P with hhPd
  rw [vh] at vhP
  -- a
  obtain ⟨fa, ea⟩ := addW fs fhP (by
    rw [vs, vhP, abs_of_pos (by positivity), abs_mul, abs_div, hσa, abs_of_pos hp0]
    linarith only [hYp2, hp1])
  rw [vs, vhP, abs_of_pos (by positivity : (0 : ℝ) < (val y) * (2 : ℝ) ^ k), abs_mul, abs_div, hσa,
    abs_of_pos hp0] at ea
  set a := s + hP with had
  have kpY : (2 : ℝ) ^ k ≤ (val y) * (2 : ℝ) ^ k / 184 := by nlinarith only [h1, hp0]
  have ba : |val a| ≤ 2 * ((val y) * (2 : ℝ) ^ k) := by
    have := abs_le_of_sub ea
    have k2 : |(val y) * (2 : ℝ) ^ k + bgS neg / 2 * (2 : ℝ) ^ k| ≤ (val y) * (2 : ℝ) ^ k + (2 : ℝ) ^ k / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by positivity : (0 : ℝ) < (val y) * (2 : ℝ) ^ k), abs_mul, abs_div, hσa, abs_of_pos hp0]
      linarith only
    linarith only [this, k2, kpY, hYp1, hYp2]
  -- T1 = a·val Lr.2
  have kaL : |val a| * |val Lr.2| ≤ 2 * ((val y) * (2 : ℝ) ^ k) * (Real.log (val y) / 2 ^ 10) :=
    mul_le_mul ba bLo (abs_nonneg _) (by positivity)
  obtain ⟨fT, eT⟩ := mulW fa fLo (by linarith only [kaL, hYpℒ2])
  set T1 := a * Lr.2 with hT1d
  have bT : |val T1| ≤ (val y) * (2 : ℝ) ^ k * Real.log (val y) / 2 ^ 8 := by
    have := abs_le_of_sub eT
    have k := abs_mul (val a) (val Lr.2)
    linarith only [this, k, kaL, hYpℒ, hYp1]
  -- r1 = C0 + c
  have bC0 : |val (f64w wBgC0)| ≤ 919 / 1000 := by rw [vC0]; norm_num
  obtain ⟨fr1, er1⟩ := addW fC0 fc (by linarith only [bC0, bc])
  set r1 := f64w wBgC0 + bgC y with hr1d
  have br1 : |val r1| ≤ 1 := by
    have := abs_le_of_sub er1; have k := abs_add_le (val (f64w wBgC0)) (val (bgC y))
    linarith only [this, k, bC0, bc]
  -- h·val Lr.1
  obtain ⟨fhL, vhL⟩ := half_exact fh fH hσ vh (by linarith only [hLh1, l1])
    (by linarith only [hLh2, l2])
  set hL := bgH neg * Lr.1 with hhLd
  have bhL : |val hL| = val Lr.1 / 2 := by
    rw [vhL, abs_mul, abs_div, hσa, abs_of_pos (by linarith only [hLh1, l1] : (0 : ℝ) < val Lr.1)]; ring
  -- m
  obtain ⟨fm, em⟩ := addW fr1 fhL (by rw [bhL]; linarith only [br1, hLh2, l2])
  rw [bhL] at em
  set m := r1 + hL with hmd
  have bm : |val m| ≤ 2 + Real.log (val y) * (51 / 100) := by
    have := abs_le_of_sub em
    have k := abs_add_le (val r1) (val hL)
    rw [bhL] at k
    linarith only [this, k, br1, hLh2, l1]
  -- m·P
  have hpW1 : 920 * (2 : ℝ) ^ k ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) := by
    have a1 := mul_le_mul_of_nonneg_left h1 hp0.le
    have a2 := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ (val y) * (2 : ℝ) ^ k)
    nlinarith only [a1, a2, hp0]
  have hpW2 : 184 * ((2 : ℝ) ^ k * Real.log (val y)) ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) := by
    have a1 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k * Real.log (val y))
    linarith only [a1]
  have hpℒ0 : 0 ≤ (2 : ℝ) ^ k * Real.log (val y) := by positivity
  have hpLh : (2 : ℝ) ^ k * val Lr.1 ≤ (2 : ℝ) ^ k * Real.log (val y) * (1 + 1 / 2 ^ 9) := by
    have := mul_le_mul_of_nonneg_left hLh2 hp0.le; linarith only [this]
  have hW0 : 5 / 2 ^ 20 ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) := by linarith only [hYpℒ, hYp1]
  have vP' : |val P| = (2 : ℝ) ^ k := by rw [vP, abs_of_pos hp0]
  have kmP : |val m| * (2 : ℝ) ^ k ≤ (2 + Real.log (val y) * (51 / 100)) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right bm hp0.le
  obtain ⟨fmP, emP⟩ := mulW fm fP (by rw [vP']; linarith only [kmP, hp1, hpW2, hpW1, hYpℒ2])
  rw [vP', vP] at emP
  set mP := m * P with hmPd
  have bmP : |val mP| ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) / 190 := by
    have := abs_le_of_sub emP
    rw [abs_mul, abs_of_pos hp0] at this
    linarith only [this, kmP, hpW1, hpW2, hW0]
  -- S1
  obtain ⟨fS1, eS1⟩ := addW fT fmP (by linarith only [bT, bmP, hYpℒ2])
  set S1 := T1 + mP with hS1d
  have bS1 : |val S1| ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) / 100 := by
    have := abs_le_of_sub eS1; have k := abs_add_le (val T1) (val mP)
    linarith only [this, k, bT, bmP, hW0]
  -- S2
  obtain ⟨fS2, eS2⟩ := addW fpl fS1 (by linarith only [bpl, bS1, hYpℒ2])
  set S2 := pl + S1 with hS2d
  have bS2 : |val S2| ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) / 90 := by
    have := abs_le_of_sub eS2; have k := abs_add_le (val pl) (val S1)
    linarith only [this, k, bpl, bS1, hW0]
  -- E·P
  have kEP : |val E| * (2 : ℝ) ^ k ≤ 32 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hE hp0.le
  obtain ⟨fEP, eEP⟩ := mulW fE fP (by rw [vP']; linarith only [kEP, hp1])
  rw [vP', vP] at eEP
  set EP := E * P with hEPd
  have bEP : |val EP| ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) / 28 := by
    have := abs_le_of_sub eEP
    rw [abs_mul, abs_of_pos hp0] at this
    linarith only [this, kEP, hpW1, hW0]
  -- r
  obtain ⟨fr, er⟩ := addW fS2 fEP (by linarith only [bS2, bEP, hYpℒ2])
  set r := S2 + EP with hrd
  have br : |val r| ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) / 2 := by
    have := abs_le_of_sub er; have k := abs_add_le (val S2) (val EP)
    linarith only [this, k, bS2, bEP, hW0]
  refine ⟨ph, r, rfl, fph, fr, by linarith only [bph, br, hYpℒ2], ?_, Φ1⟩
  -- the decomposition
  have key : val ph + val r - (2 : ℝ) ^ k * bgPhi neg (val y) (val E) =
      (val r - (val S2 + val EP)) + (val S2 - (val pl + val S1)) + (val S1 - (val T1 + val mP)) +
      (val T1 - val a * val Lr.2) + (val mP - val m * (2 : ℝ) ^ k) + (val EP - val E * (2 : ℝ) ^ k) +
      (2 : ℝ) ^ k * (val m - (val r1 + val hL)) + (2 : ℝ) ^ k * (val r1 - (val (f64w wBgC0) + val (bgC y))) +
      (2 : ℝ) ^ k * (val (bgC y) - (1 / (12 * (val y)) - 1 / (360 * (val y) ^ 3))) +
      (val a - ((val y) * (2 : ℝ) ^ k + bgS neg / 2 * (2 : ℝ) ^ k)) * val Lr.2 + (2 : ℝ) ^ k * ((val y) + bgS neg / 2) * (val Lr.1 + val Lr.2 - Real.log (val y)) := by
    rw [vs, vD] at vpl
    rw [vhL]
    unfold bgPhi
    linear_combination vpl
  rw [key]
  have t7 : |(2 : ℝ) ^ k * (val m - (val r1 + val hL))| ≤ (2 : ℝ) ^ k * ((1 + val Lr.1 / 2) / 2 ^ 53 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_of_pos hp0]
    refine mul_le_mul_of_nonneg_left (em.trans ?_) hp0.le
    linarith only [br1]
  have t8 : |(2 : ℝ) ^ k * (val r1 - (val (f64w wBgC0) + val (bgC y)))| ≤ (2 : ℝ) ^ k * (1 / 2 ^ 53 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_of_pos hp0]
    refine mul_le_mul_of_nonneg_left (er1.trans ?_) hp0.le
    linarith only [bC0, bc]
  have t9 : |(2 : ℝ) ^ k * (val (bgC y) - (1 / (12 * (val y)) - 1 / (360 * (val y) ^ 3)))| ≤ (2 : ℝ) ^ k * (1 / 2 ^ 60) := by
    rw [abs_mul, abs_of_pos hp0]; exact mul_le_mul_of_nonneg_left ec hp0.le
  have ta : |(val a - ((val y) * (2 : ℝ) ^ k + bgS neg / 2 * (2 : ℝ) ^ k)) * val Lr.2| ≤
      (((val y) * (2 : ℝ) ^ k + (2 : ℝ) ^ k / 2) / 2 ^ 53 + 1 / 2 ^ 1000) * (Real.log (val y) / 2 ^ 10) := by
    rw [abs_mul]
    refine mul_le_mul (ea.trans (le_of_eq (by ring))) bLo (abs_nonneg _) (by positivity)
  have tL : |(2 : ℝ) ^ k * ((val y) + bgS neg / 2) * (val Lr.1 + val Lr.2 - Real.log (val y))| ≤ ((2 : ℝ) ^ k * ((val y) + 1 / 2)) * (Real.log (val y) / 2 ^ 61) := by
    rw [abs_mul]
    refine mul_le_mul ?_ eL (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_pos hp0]
    refine mul_le_mul_of_nonneg_left ?_ hp0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hY0, abs_div, hσa]; norm_num
  have t4 : |val T1 - val a * val Lr.2| ≤ (val y * (2 : ℝ) ^ k * Real.log (val y)) / 2 ^ 62 + 1 / 2 ^ 1000 := by
    linarith only [eT, kaL]
  have t5 : |val mP - val m * (2 : ℝ) ^ k| ≤ (2 + Real.log (val y) * (51 / 100)) * (2 : ℝ) ^ k / 2 ^ 53 + 1 / 2 ^ 1000 := by
    linarith only [emP, kmP]
  have t6 : |val EP - val E * (2 : ℝ) ^ k| ≤ 32 * (2 : ℝ) ^ k / 2 ^ 53 + 1 / 2 ^ 1000 := by
    linarith only [eEP, kEP]
  have hΦp := mul_le_mul_of_nonneg_left Φ2 hp0.le
  have hΦ0 : 0 ≤ (2 : ℝ) ^ k * bgPhi neg (val y) (val E) := by have := mul_le_mul_of_nonneg_left Φ1 hp0.le; nlinarith only [this, hpℒ0]
  have q1 := abs_le.1 er
  have q2 := abs_le.1 eS2
  have q3 := abs_le.1 eS1
  have q4 := abs_le.1 t4
  have q5 := abs_le.1 t5
  have q6 := abs_le.1 t6
  have q7 := abs_le.1 t7
  have q8 := abs_le.1 t8
  have q9 := abs_le.1 t9
  have qa := abs_le.1 ta
  have qL := abs_le.1 tL
  rw [abs_le]
  constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1,
    q6.2, q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, qa.1, qa.2, qL.1, qL.2, bS2, bEP, bpl, bS1, bT, bmP,
    hpLh, hpW1, hpW2, hW0, hΦp, hΦ0, l2, hp1]

end Mathri.Lgamma
