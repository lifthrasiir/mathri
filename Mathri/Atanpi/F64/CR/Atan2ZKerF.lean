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
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.Atan2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The product of a wide `R` with `K`, times `r`: the error is relative, `R·r` being small. -/
private theorem z2_mul_wide {R K r : Binary64} (fR : Fin64 R) (fK : Fin64 K) (hR : |val R| ≤ 2 ^ 602)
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

set_option maxHeartbeats 1000000 in
/-- **The first stage of `atan2pi`.** -/
theorem atan2piZK_spec {W : A64CRWords} (hI : Z2Coef W (1 / Real.pi)) {σ Cs f : ℝ}
    {t h l c cl as bs a b : Binary64} (hA : Z2Arg (1 / Real.pi) σ Cs f t h l c cl as bs a b) :
    ZNear (19 / 10 / 2 ^ 64) (atan2piZK W t h l c cl as bs a b).1 (atan2piZK W t h l c cl as bs a b).2 f := by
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
  obtain ⟨gzh, gR, gr, aR, ar, hz, hzz⟩ := z2Arg_red hA rfl rfl rfl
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
  generalize z2Res (z2Nh t as bs / z2Dh t a b) (z2Nh t as bs) (z2Nl t as bs) (z2Dh t a b)
    (z2Dl t a b) = r at gr ar hzz ⊢
  generalize z2Nh t as bs / z2Dh t a b = zh at gzh hz hzz ⊢
  generalize d64 wOne64 / z2Dh t a b = R at gR aR hzz ⊢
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
  -- `ph`, `pl`
  obtain ⟨fph, eph, -⟩ := rn_mul gzh fK hz1 bK (by norm_num)
  replace eph := weaken_η eph
  obtain ⟨hphb, hph1, hphF, hplb⟩ := kpi_ph κ0 κ1 κ2 hF0 hH hHF hHF' hzb hK bKl eph
  obtain ⟨fpl, epl, bpl⟩ := rn_fma gzh fK (neg_fin fph) hz1 bK (C := 1)
    (by rw [val_neg fph, abs_neg]; linarith only [hph1]) (by norm_num)
  rw [val_neg fph, ← sub_eq_add_neg] at epl
  replace epl := weaken_η epl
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
  obtain ⟨f0, e0⟩ := z2_fma_wide gzh fKl ffl (by
    have h1 := abs_add_le (val zh * val (d64 wIPl)) (val fl)
    have h2 := pm hz1 bKl
    linarith only [h1, h2, bfl, hF1])
  have hzKl : |val zh * val (d64 wIPl)| ≤ |f| / 2 ^ 52 := by
    have := pm hzF bKl; linarith only [this, hF0]
  have hl0 : |val (ExecFloat.Binary.fma zh (d64 wIPl) fl)| ≤ 1 := by
    have h1 := abs_add_le (val zh * val (d64 wIPl)) (val fl)
    have h2 := abs_le_of_sub e0
    linarith only [h1, h2, hzKl, bfl, hF1]
  have hpl1 : |val (ExecFloat.Binary.fma zh (d64 wIPh) (-(zh * d64 wIPh)))| ≤ 1 := by
    have := abs_le_of_sub epl; linarith only [this, hplb, hF1]
  obtain ⟨fl2, el2, -⟩ := rn_add f0 fpl hl0 hpl1 (by norm_num)
  obtain ⟨hlow, hlowb⟩ := kpi_low hF0 hzKl hplb bfl e0 epl (weaken_η el2)
  generalize ExecFloat.Binary.fma zh (d64 wIPl) fl + ExecFloat.Binary.fma zh (d64 wIPh) (-(zh * d64 wIPh)) =
    low at fl2 hlow hlowb ⊢
  -- `R·K`
  obtain ⟨fk, ek⟩ := z2_mul_wide gR fK (r := r) aR bK ar
  have hkb : |val (R * d64 wIPh) * val r| ≤ |f| / 2 ^ 45 := kpi_Rr hF0 bK hRr ek
  obtain ⟨fx, ex⟩ := z2_fma_wide fk gr fl2 (by
    have := abs_add_le (val (R * d64 wIPh) * val r) (val low)
    linarith only [this, hkb, hlowb, hF1])
  obtain ⟨hx, hxs⟩ := kpi_x1 κ0 κ1 hF0 hHF' hQF hzF hRr hzz bK bKl hK efl hlow hlowb hkb ek ex
  generalize ExecFloat.Binary.fma (R * d64 wIPh) r low = x1 at fx hx hxs ⊢
  -- the polynomial and the sum
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := z2_poly hI κ0 κ1 gzh hz1
  generalize a64ZP W (zh * zh) = P at fP bP hc hcb ⊢
  generalize zh * (zh * zh) = T at fT bT hc hcb ⊢
  obtain ⟨fr2, e2, br2⟩ := rn_fma fT fP fx bT bP (show |val x1| ≤ 1 by linarith only [hxs, hF1])
    (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fe br2 (show _ ≤ (1 : ℝ) by linarith only [he', hF1]) (by norm_num)
  obtain ⟨hE, hL⟩ := kq_sum κ0 κ1 hF0' hHF hH hz hc hcb
    hse he' hx hxs e2 e3
  rw [← hf] at hE
  exact ⟨fs, fL, hE, hL, le_trans (by norm_num) hF0, hF1.trans (by norm_num)⟩

end Mathri.Atanpi
