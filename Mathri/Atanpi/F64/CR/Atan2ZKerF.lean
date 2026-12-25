/-
The kernel of the two-stage binary64 `atan2pi` (`Mathri.Atanpi.atan2piZK`) as a binary64 program, as
`Mathri.Atan2.atan2ZK_spec`, with the angles and the polynomial over `π`: `s + L` is within
`1.9·2^-64·|f|` of the result `f` (`atan2piZK_spec`).
-/
module

public import Mathri.Atanpi.F64.CR.Atan2ZFn
public import Mathri.Atan2.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atan2.F64.CR.ZKerR
import Mathri.Atanpi.F64.CR.Atan2ZKerR
import Mathri.Atan2.F64.CR.ZRemN
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.Atan2 FloatLib.Floats
open Mathri.Atan2.Row (ma)

set_option exponentiation.threshold 2000

/-- The product of a wide `R` with `K`, times `r`: the error is relative, `R·r` being small. -/
theorem z2_mul_wide {R K r : Binary64} (fR : Fin64 R) (fK : Fin64 K) (hR : |val R| ≤ 2 ^ 602)
    (hK : |val K| ≤ 1 / 3) (hr : |val r| ≤ 2 ^ 610) : Fin64 (R * K) ∧
      |val (R * K) * val r - val R * val K * val r| ≤
        1 / 9007199254740992 * |val R * val K * val r| + 1 / 2 ^ 400 := by
  have h1 := pm hR hK
  have f := mul_fin fR fK (h1.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num : 602 ≤ 1023))
    linarith only [show (0 : ℝ) ≤ 2 ^ 602 by positivity]))
  have e : |val (R * K) - val R * val K| ≤ u * |val R * val K| + η := by
    rw [mul_val f]; exact roundAt_err _
  have hη : η * 2 ^ 610 ≤ 1 / 2 ^ 400 := by
    rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg]; norm_cast; rw [one_div],
      show (2 : ℝ) ^ 610 = 2 ^ (610 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h0 := abs_nonneg (val r)
  have k := mul_le_mul_of_nonneg_right e h0
  have k2 : η * |val r| ≤ 1 / 2 ^ 400 :=
    (mul_le_mul_of_nonneg_left hr (two_zpow_pos (-1075)).le).trans hη
  refine ⟨f, ?_⟩
  rw [← sub_mul, abs_mul, abs_mul (val R * val K)]
  rw [u_eq] at k
  generalize η = e0 at *
  linarith only [k, k2]

/-- What `ph = RN(zh·K)` misses, without FMA. -/
private theorem a2pZ_rem {zh : Binary64} (fz : Fin64 zh) (hz1 : |val zh| ≤ 1 / 20)
    (fph : Fin64 (zh * d64 wIPh)) (hzs : val zh = 0 ∨ 1 / 2 ^ 118 ≤ |val zh|) :
    Fin64 (z2Rem zh (zh * d64 wIPh) (d64 wIPh)) ∧
      |val (z2Rem zh (zh * d64 wIPh) (d64 wIPh)) - (val (zh * d64 wIPh) - val zh * val (d64 wIPh))| ≤
        |val zh| / 2 ^ 74 + 1 / 2 ^ 390 := by
  obtain ⟨fK, -, bK, bKl, hK⟩ := ap64_K
  have K0 : 31 / 100 ≤ val (d64 wIPh) := by
    have h1 := (abs_le.1 hK).1
    have h2 := (abs_le.1 bKl).2
    have h3 : 315 / 1000 ≤ 1 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d2]
    linarith only [h1, h2, h3]
  have K1 := (abs_le.1 bK).2
  have e := roundAt_err (val zh * val (d64 wIPh))
  rw [← mul_val fph] at e
  have hKp : 0 < val (d64 wIPh) := by linarith only [K0]
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / val (d64 wIPh) := ⟨_, rfl⟩
  have hib : i * val (d64 wIPh) = 1 := by rw [hi]; field_simp
  have hi0 : 0 < i := by rw [hi]; positivity
  have hi1 : i ≤ 4 := by rw [hi, div_le_iff₀ hKp]; linarith only [K0]
  have S : Sc (val (d64 wIPh)) i := ⟨hKp, hib,
    hi1.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 600))),
    K1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))⟩
  have h600 : (1 : ℝ) / 2 ^ 600 ≤ val (d64 wIPh) := by
    refine le_trans ?_ K0
    exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : 2 ≤ 600))).trans (by norm_num)
  have hη : η ≤ 1 / 2 ^ 404 := by
    rw [show (1 : ℝ) / 2 ^ 404 = 2 ^ (-404 : ℤ) by rw [zpow_neg]; norm_cast; rw [one_div]]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨p, hp⟩ : ∃ p, p = val (zh * d64 wIPh) := ⟨_, rfl⟩
  rw [← hp] at e ⊢
  have hz0 := abs_nonneg (val zh)
  -- `N = ph/K` near `zh`
  have hN : |p * i - val zh| ≤ 1 / 9007199254740992 * |val zh| + 1 / 2 ^ 402 := by
    have e1 : p * i - val zh = (p - val zh * val (d64 wIPh)) * i := by linear_combination (val zh) * hib
    rw [e1, abs_mul, abs_of_pos hi0]
    have k1 := mul_le_mul_of_nonneg_right e hi0.le
    have k2 : |val zh * val (d64 wIPh)| * i = |val zh| := by
      rw [abs_mul, abs_of_pos hKp, mul_assoc, mul_comm _ i, hib, mul_one]
    have k3 := mul_le_mul hη hi1 hi0.le (by positivity)
    rw [u_eq] at k1
    linarith only [k1, k2, k3]
  have hN1 := abs_le_of_sub hN
  have hN2 : |val zh| ≤ |p * i| + |p * i - val zh| := by
    have := abs_sub_abs_le_abs_sub (val zh) (p * i)
    rw [abs_sub_comm] at this; linarith only [this]
  have t400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 130 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f, h⟩ := z2_rem_n (z := zh) (n := zh * d64 wIPh) (d := d64 wIPh) (N := p * i) (D := 1) S h600
    fz fph fK (by rw [hp]) (by rw [mul_comm]; exact hib) (by rw [abs_one]) (by rw [abs_one]; norm_num)
    (by linarith only [hN1, hz1, t400]) (fun h => by
      rcases hzs with h' | h'
      · exact h'
      · rw [h, abs_zero] at hN2
        rw [h] at hN
        linarith only [hN2, hN, h', t400]) (by
      rcases hzs with h' | h'
      · left
        have : p = 0 := by
          rw [hp, mul_val fph, h', zero_mul]
          exact roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩
        rw [this, zero_mul]
      · right; linarith only [hN2, hN, h', t400])
    (by rw [div_one, abs_sub_comm]; linarith only [hN, hN2, hz0])
  refine ⟨f, ?_⟩
  have e2 : val (z2Rem zh (zh * d64 wIPh) (d64 wIPh)) - (p - val zh * val (d64 wIPh)) =
      (val (z2Rem zh (zh * d64 wIPh) (d64 wIPh)) * i - (p * i - val zh * 1)) * val (d64 wIPh) := by
    linear_combination (p - val (z2Rem zh (zh * d64 wIPh) (d64 wIPh))) * hib
  rw [e2, abs_mul, abs_of_pos hKp]
  have k := mul_le_mul h K1 hKp.le ((abs_nonneg _).trans h)
  have t396 : (1 : ℝ) / 2 ^ 396 ≤ 1 / 2 ^ 390 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t400' : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 390 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [k, hN1, hz0, t396, t400']

/-- The small terms of the product by `K + Kl`. -/
theorem a2pZLow_spec (fm : Bool) {zh fl : Binary64} {F : ℝ} (fz : Fin64 zh)
    (fph : Fin64 (zh * d64 wIPh)) (ffl : Fin64 fl) (hF0 : 1 / 2 ^ 63 ≤ F) (hF1 : F ≤ 8)
    (hz1 : |val zh| ≤ 1 / 20) (hzF : |val zh| ≤ 35 / 10 * F) (hph1 : |val (zh * d64 wIPh)| ≤ 1 / 20)
    (hzKl : |val zh * val (d64 wIPl)| ≤ F / 2 ^ 52)
    (hplb : |val zh * val (d64 wIPh) - val (zh * d64 wIPh)| ≤ F / 2 ^ 52) (bfl : |val fl| ≤ F / 2 ^ 44)
    (hzs : fm = false → val zh = 0 ∨ 1 / 2 ^ 118 ≤ |val zh|) :
    Fin64 (a2pZLow fm zh (zh * d64 wIPh) fl) ∧
      |val (a2pZLow fm zh (zh * d64 wIPh) fl) - (val zh * val (d64 wIPl) + val fl +
        (val zh * val (d64 wIPh) - val (zh * d64 wIPh)))| ≤ F / 2 ^ 71 ∧
      |val (a2pZLow fm zh (zh * d64 wIPh) fl)| ≤ F / 2 ^ 42 := by
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  have h1 := abs_add_le (val zh * val (d64 wIPl)) (val fl)
  obtain ⟨f0, e0⟩ := z2_ma_wide fm fz fKl ffl (hzKl.trans (by linarith only [hF1]))
    (by linarith only [h1, hzKl, bfl, hF1])
  have hl0 : |val (ma fm zh (d64 wIPl) fl)| ≤ 1 := by
    have h2 := abs_le_of_sub e0
    linarith only [h1, h2, hzKl, bfl, hF1]
  cases fm
  · obtain ⟨fr, er⟩ := a2pZ_rem fz hz1 fph (hzs rfl)
    have epl : |-val (z2Rem zh (zh * d64 wIPh) (d64 wIPh)) -
        (val zh * val (d64 wIPh) - val (zh * d64 wIPh))| ≤ F / 2 ^ 72 := by
      rw [show ∀ x y z : ℝ, -x - (y - z) = -(x - (z - y)) from fun x y z => by ring, abs_neg]
      linarith only [er, hzF, hF0]
    have h3 := abs_le_of_sub epl
    rw [abs_neg] at h3
    obtain ⟨f2, e2, -⟩ := rn_sub f0 fr hl0 (show _ ≤ (1 : ℝ) by linarith only [h3, hplb, hF1]) (by norm_num)
    rw [sub_eq_add_neg] at e2
    exact ⟨f2, kpi_low hF0 hzKl hplb bfl e0 epl (weaken_η e2)⟩
  · obtain ⟨fpl, epl, bpl⟩ := rn_fma fz fK (neg_fin fph) hz1 bK (C := 1)
      (by rw [val_neg fph, abs_neg]; linarith only [hph1]) (by norm_num)
    rw [val_neg fph, ← sub_eq_add_neg] at epl
    replace epl := weaken_η epl
    have h3 := abs_le_of_sub epl
    obtain ⟨f2, e2, -⟩ := rn_add f0 fpl hl0 (show _ ≤ (1 : ℝ) by linarith only [h3, hplb, hF1]) (by norm_num)
    exact ⟨f2, kpi_low hF0 hzKl hplb bfl e0 (by linarith only [epl, hplb, hF0]) (weaken_η e2)⟩

set_option maxHeartbeats 1000000 in
/-- **The first stage of `atan2pi`.** -/
theorem atan2piZK_spec {W : A64CRWords} (hI : Z2Coef W (1 / Real.pi)) (fm : Bool) {σ Cs f : ℝ}
    {t h l c cl as bs a b : Binary64} (hA : Z2Arg (1 / Real.pi) σ Cs f t h l c cl as bs a b) :
    ZNear (19 / 10 / 2 ^ 64) (atan2piZK W fm t h l c cl as bs a b).1 (atan2piZK W fm t h l c cl as bs a b).2 f := by
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  obtain ⟨κ0, κ1⟩ : 3 / 10 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 1 := by
    have h1 := Real.pi_gt_three
    have h2 := Real.pi_lt_d2
    constructor
    · rw [le_div_iff₀ Real.pi_pos]; linarith only [h2]
    · rw [div_le_one Real.pi_pos]; linarith only [h1]
  have κ2 : 1 / Real.pi ≤ 334 / 1000 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_three]
  generalize 1 / Real.pi = κ at *
  have hq1 : val a / val b ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le hA.a0 hA.ab)]; exact hA.ab
  obtain ⟨gzh, gR, gr, aR, ar, hz, hzz, hzs⟩ := z2Arg_red hA fm rfl rfl rfl
  obtain ⟨hf, hH, hHF, hθ0, hθ1, hθF, hT, hl, hF0, hQF, hh⟩ :=
    z2_pre κ0 hA.hσ hA.q0 hq1 hA.at_ hA.hf hA.hAF
  have hF0' : 1 / 2 ^ 100 ≤ |f| := le_trans (by norm_num) hF0
  have hG : |σ * (κ * Real.arctan (val t))| = κ * Real.arctan (val t) := by
    rw [abs_mul, show |σ| = 1 by rcases hA.hσ with h | h <;> rw [h] <;> norm_num, one_mul,
      abs_of_nonneg (mul_nonneg (by linarith only [κ0]) hθ0)]
  obtain ⟨ffh, ffl, efl, bfl, bfh, hfh⟩ := z2_front κ0 κ1 hA.hC hA.fh hA.fl hθ0 hθ1 hG
    hT hl hF0' hθF hA.hCF
  unfold atan2piZK
  dsimp only
  generalize z2Res (z2Nh t as bs fm / z2Dh t a b fm) (z2Nh t as bs fm) (z2Nl t as bs fm) (z2Dh t a b fm)
    (z2Dl t a b fm) fm = r at gr ar hzz ⊢
  generalize z2Nh t as bs fm / z2Dh t a b fm = zh at gzh hz hzz hzs ⊢
  generalize d64 wOne64 / z2Dh t a b fm = R at gR aR hzz ⊢
  generalize (cl + l) + ((c - (c + h)) + h) = fl at ffl efl bfl ⊢
  generalize σ * (val a / val b - val t) / (1 + val t * (val a / val b)) = H at hf hH hHF hh hz hzz
  have hF1 := hA.hF1
  have hQ0 := hA.q0
  generalize val a / val b = Q at *
  have hHa := abs_nonneg H
  have hzb := abs_le_of_sub hz
  have hz1 : |val zh| ≤ 1 / 127 := by linarith only [hzb, hH]
  have hκH : 3 / 10 * |H| ≤ κ * |H| := mul_le_mul_of_nonneg_right κ0 hHa
  have hHF' : |H| ≤ 34 / 10 * |f| := by linarith only [hκH, hHF, hF0]
  have hzF : |val zh| ≤ 35 / 10 * |f| := by linarith only [hzb, hHF', hF0]
  -- `ph`
  obtain ⟨fph, eph, -⟩ := rn_mul gzh fK hz1 bK (by norm_num)
  replace eph := weaken_η eph
  obtain ⟨hphb, hph1, hphF, hplb⟩ := kpi_ph κ0 κ1 κ2 hF0 hH hHF hHF' hzb hK bKl eph
  -- Fast2Sum of `fh` and `ph`
  have hord := kpi_ord κ0 hh hfh hphb hph1
  obtain ⟨fs, fe, hse, he, hz0⟩ := z2_f2s ffh fph (by linarith only [bfh]) (by linarith only [hph1]) hord
  -- the bound of `e`
  have bfF := kpi_fh κ0 hF0 hf hHF bfl efl
  have he' : |val ((c + h) - ((c + h) + zh * d64 wIPh) + zh * d64 wIPh)| ≤ |f| / 2 ^ 40 := by
    have := abs_add_le (val (c + h)) (val (zh * d64 wIPh)); linarith only [this, he, bfF, hphF, hF0]
  -- the small terms
  have hRr : |val R * val r| ≤ |f| / 2 ^ 46 := by
    rw [show val R * val r = (val zh + val R * val r - H) - (val zh - H) by ring]
    have := abs_sub (val zh + val R * val r - H) (val zh - H)
    linarith only [this, hzz, hz, hHF', hQF, hF0]
  have hzKl : |val zh * val (d64 wIPl)| ≤ |f| / 2 ^ 52 := by
    have := pm hzF bKl; linarith only [this, hF0]
  obtain ⟨fl2, hlow, hlowb⟩ := a2pZLow_spec fm gzh fph ffl hF0 (hF1.trans (by norm_num)) (hz1.trans (by norm_num)) hzF
    (hph1.trans (by norm_num)) hzKl hplb bfl hzs
  generalize a2pZLow fm zh (zh * d64 wIPh) fl = low at fl2 hlow hlowb ⊢
  -- `R·K`
  obtain ⟨fk, ek⟩ := z2_mul_wide gR fK (r := r) aR bK ar
  have hkb : |val (R * d64 wIPh) * val r| ≤ |f| / 2 ^ 45 := kpi_Rr hF0 bK hRr ek
  obtain ⟨fx, ex⟩ := z2_ma_wide fm fk gr fl2 (hkb.trans (by linarith only [hF1])) (by
    have := abs_add_le (val (R * d64 wIPh) * val r) (val low)
    linarith only [this, hkb, hlowb, hF1])
  obtain ⟨hx, hxs⟩ := kpi_x1 κ0 κ2 hF0 hHF' hQF hzF hRr hzz bK bKl hK efl hlow hlowb hkb ek ex
  generalize ma fm (R * d64 wIPh) r low = x1 at fx hx hxs ⊢
  -- the polynomial and the sum
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := z2_poly hI κ0 κ1 fm gzh hz1
  generalize z2P fm W (zh * zh) = P at fP bP hc hcb ⊢
  generalize zh * (zh * zh) = T at fT bT hc hcb ⊢
  obtain ⟨fr2, e2, br2⟩ := z2_sum_ma fm fT fP fx bT bP (show |val x1| ≤ 1 by linarith only [hxs, hF1])
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fe br2 (show _ ≤ (1 : ℝ) by linarith only [he', hF1]) (by norm_num)
  obtain ⟨hE, hL⟩ := kq_sum κ0 κ1 hF0' hHF hH hz hc hcb
    hse he' hx hxs e2 e3
  rw [← hf] at hE
  exact ⟨fs, fL, hE, hL, le_trans (by norm_num) hF0, hF1.trans (by norm_num)⟩

end Mathri.Atanpi
