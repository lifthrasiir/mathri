/-
The first stage of the two-stage binary64 `atan` (`Mathri.Atan.a64KZ`) as a binary64 program: `a - t`
and `1 - dh` exact, every other operation finite and within `u·|exact| + η`, then
`Mathri.Atan.kx_quot` (the quotient, with `res·R` exact), `Mathri.Atan.kz_poly` (the polynomial), the
exact Fast2Sum (`Mathri.Atan.f2s_spec`) and `Mathri.Atan.kz_real`: `s + L` is within
`2^-68·arctan a` of `arctan a` (`a64KZ_spec`), as the test `Mathri.Atan.zt_near68` asks; below the
table, within `2^-64·arctan a` (`a64KZ0_spec`).
-/
module

public import Mathri.Atan.F64.CR.ZFn
public import Mathri.Atan.F64.CR.FastInst
import Mathri.Atan.F64.CR.XKerQ
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.ZKerR
import Mathri.Atan.F64.RedEFT
import Mathri.Atan.F64.CoreW
import Mathri.Real.Atan
import Mathri.F64.Exact
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.NoFma FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `1 - v` is a binary64 value for a binary64 value `1 ≤ v ≤ 2^17`. -/
private theorem onGrid_one_sub {v : ℝ} (hv : OnGrid v) (h1 : 1 ≤ v) (h2 : v ≤ 2 ^ 17) :
    OnGrid (1 - v) := by
  have hv0 : 0 < v := by linarith only [h1]
  obtain ⟨E, hE1, hE2⟩ := exists_binade hv0.ne'
  rw [abs_of_pos hv0] at hE1 hE2
  have hE0 : 0 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at this
    linarith only [this, hE2, h1]
  have hE17 : E ≤ 17 := by
    by_contra hc
    have : (2 : ℝ) ^ (18 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hE1, h2]
  obtain ⟨n, hn⟩ := exists_int_of_le hv E (by rwa [abs_of_pos hv0])
  have hm : IsMul (E - 52) (1 - v) := IsMul.sub (IsMul.one (by omega)) ⟨n, hn⟩
  refine onGrid_isMul (by omega) hm (B := v - 1) (by rw [abs_sub_comm, abs_of_nonneg (by
    linarith only [h1])]) ?_
  rw [show E - 52 + 53 = E + 1 by ring]
  linarith only [hE2]

set_option maxHeartbeats 1000000 in
/-- **The first stage** on the extended table, for `2^-8·(1 + 2^-7) ≤ a < 255`. -/
theorem a64KZ_spec {W : A64CRWords} (hI : A64CRInst W) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 56 ≤ val a) (hb : ¬ (bits64 a).toNat < wTay2)
    (hb1 : (bits64 a).toNat < wX255) :
    ZNear (1 / 2 ^ 68) (a64KZ W F64.XData.Th F64.XData.Tl a).1 (a64KZ W F64.XData.Th F64.XData.Tl a).2
      (Real.arctan (val a)) := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := a64X_tab hk
  have eH : a64Tab F64.XData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Th.getD k 0).toNat := hidx _ a64X_lenH
  have eL : a64Tab F64.XData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Tl.getD k 0).toNat := hidx _ a64X_lenL
  dsimp only [a64KZ]
  rw [eH, eL]
  generalize d64 (F64.XData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.XData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  obtain ⟨f3, hc3⟩ := hI.c3
  obtain ⟨f5, hc5⟩ := hI.c5
  obtain ⟨f7, hc7⟩ := hI.c7
  obtain ⟨f9, hc9⟩ := hI.c9
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hQp : 0 < val a := by linarith only [hQ0]
  have htp : 0 < val t := by linarith only [ht0]
  have ha1 : |val a| ≤ 255 := by rw [abs_of_pos hQp]; linarith only [hq1]
  have ht1' : |val t| ≤ 256 := by rw [abs_of_pos htp]; exact ht1
  have h1a : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  -- `n = a - t`, exact
  obtain ⟨fn, hnv⟩ := sub_ex fa ft hg (hQt.trans (by linarith only [hq1]))
  have hna : |val (a - t)| ≤ 2 := by rw [hnv]; exact hQt.trans (by linarith only [hq1])
  -- `dh = RN(a·t + 1) ≥ 1`
  have hat : 0 ≤ val a * val t := (mul_pos hQp htp).le
  obtain ⟨gdh, edh, adh⟩ := rn_fma fa ft f1 ha1 ht1' h1a (by norm_num)
  rw [v1] at edh
  have hdh1 : 1 ≤ val (ExecFloat.Binary.fma a t (d64 wOne64)) := by
    rw [fma_val gdh, v1]; exact rn_ge onGrid_one (by linarith only [hat])
  have hdh2 : val (ExecFloat.Binary.fma a t (d64 wOne64)) ≤ 2 ^ 17 := by
    have := (abs_le.1 adh).2; linarith only [this]
  generalize ExecFloat.Binary.fma a t (d64 wOne64) = dh at *
  -- `1 - dh`, exact
  obtain ⟨gom, vom⟩ := sub_ex f1 gdh (by rw [v1]; exact onGrid_one_sub (onGrid_val gdh) hdh1 hdh2)
    (by rw [v1, abs_le]; constructor <;> linarith only [hdh1, hdh2])
  rw [v1] at vom
  have hom : |val (d64 wOne64 - dh)| ≤ 2 ^ 17 := by
    rw [vom, abs_le]; constructor <;> linarith only [hdh1, hdh2]
  -- `dl = RN(a·t + (1 - dh))`
  obtain ⟨gdl, edl, adl⟩ := rn_fma fa ft gom ha1 ht1' hom (by norm_num)
  rw [vom] at edl
  generalize ExecFloat.Binary.fma a t (d64 wOne64 - dh) = dl at *
  have hdh12 : 1 / 2 ≤ val dh := by linarith only [hdh1]
  have hdha : |val dh| ≤ 2 ^ 17 := by rw [abs_of_pos (by linarith only [hdh1])]; exact hdh2
  -- `zh = RN(n/dh)`, `R = RN(1/dh)`
  obtain ⟨gzh, ezh, azh⟩ := rn_div fn gdh hna hdh12 (by norm_num)
  obtain ⟨gR, eR, aR⟩ := rn_div f1 gdh h1a hdh12 (by norm_num)
  rw [v1] at eR
  generalize (a - t) / dh = zh at *
  generalize d64 wOne64 / dh = R at *
  -- `r1 = RN(n - zh·dh)`
  have gnz := neg_fin gzh
  have anz : |val (-zh)| ≤ 2 * (2 * 2) + 1 := by rw [val_neg gzh, abs_neg]; exact azh
  obtain ⟨gr1, er1, ar1⟩ := rn_fma gnz gdh fn anz hdha hna (by norm_num)
  rw [val_neg gzh, show -val zh * val dh + val (a - t) = val (a - t) - val zh * val dh by ring]
    at er1
  generalize ExecFloat.Binary.fma (-zh) dh (a - t) = r1 at *
  -- `res = RN(r1 - zh·dl)`
  obtain ⟨gr, er, ar⟩ := rn_fma gnz gdl gr1 anz adl ar1 (by norm_num)
  rw [val_neg gzh, show -val zh * val dl + val r1 = val r1 - val zh * val dl by ring] at er
  generalize ExecFloat.Binary.fma (-zh) dl r1 = r at *
  -- the quotient
  rw [hnv] at ezh er1
  have hD1 : 1 ≤ 1 + val a * val t := by linarith only [hat]
  have hD2 : 1 + val a * val t ≤ 2 ^ 17 := by
    have := mul_le_mul ha1 ht1' (abs_nonneg _) (by norm_num)
    rw [abs_of_pos hQp, abs_of_pos htp] at this
    linarith only [this]
  have hHn : |(val a - val t) / (1 + val a * val t)| ≤ 2 := by
    have hD0 : (0 : ℝ) < 1 + val a * val t := by linarith only [hD1]
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have := hQt.trans (show val a / 2 ^ 7 ≤ 2 by linarith only [hq1])
    nlinarith only [this, hD1]
  have ed' : |val dh - (1 + val a * val t)| ≤
      1 / 9007199254740992 * |1 + val a * val t| + 1 / 2 ^ 200 := by
    have := weaken_η edh; rwa [add_comm (val a * val t)] at this
  have edl' : |val dl - (1 + val a * val t - val dh)| ≤
      1 / 9007199254740992 * |1 + val a * val t - val dh| + 1 / 2 ^ 200 := by
    have := weaken_η edl
    rwa [show val a * val t + (1 - val dh) = 1 + val a * val t - val dh by ring] at this
  have hz := kx_zh hD1 hdh1 ed' (weaken_η ezh)
  have hzz := kx_quot hD1 hD2 hdh1 hHn ed' edl' (weaken_η ezh) (weaken_η eR) (weaken_η er1)
    (q := val zh * val dl) (zl := val R * val r) (by rw [sub_self, abs_zero]; positivity)
    (weaken_η er) (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨hTh0, hTh1, hzT, hz1, hA0, hA1⟩ := kx_pre hQ0 hQt hTab hTl hz
  clear edl edh ed' edl' eR er1 ezh er
  -- the polynomial
  obtain ⟨fS, eS, bS⟩ := rn_mul gzh gzh hz1 hz1 (by norm_num)
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 3 → |c| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [this, h']
  have b3 := c1 hc3 (by norm_num); have b5 := c1 hc5 (by norm_num)
  have b7 := c1 hc7 (by norm_num); have b9 := c1 hc9 (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rn_mul gzh fS hz1 bS (by norm_num)
  obtain ⟨fS2, eS2, bS2⟩ := rn_mul fS fS bS bS (by norm_num)
  obtain ⟨f97, e97, b97⟩ := rn_fma fS f9 f7 bS b9 b7 (by norm_num)
  obtain ⟨f53, e53, b53⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rn_fma fS2 f97 f53 bS2 b97 b53 (by norm_num)
  obtain ⟨hc, hcb⟩ := kz_poly hz1 hc3 hc5 hc7 hc9 eS eT eS2 e97 e53 eP
  generalize ExecFloat.Binary.fma (zh * zh * (zh * zh)) (ExecFloat.Binary.fma (zh * zh)
    (d64 W.wC9) (d64 W.wC7)) (ExecFloat.Binary.fma (zh * zh) (d64 W.wC5) (d64 W.wC3)) = P at *
  generalize zh * (zh * zh) = T at *
  clear eS eT eS2 e97 e53 eP bS bS2 b97 b53
  -- Fast2Sum
  obtain ⟨fs1, fs2, vs1, vsum⟩ := f2s_spec fTh gzh hTh0 (by linarith only [hTh1]) hzT
  have hTs0 : 0 ≤ val Th + val zh := by
    have := abs_le.1 hzT; linarith only [this.1, hTh0]
  have hs2 : |val (a64F2S Th zh).2| ≤ 1 / 2 ^ 52 := by
    have := rn_err (val Th + val zh)
    rw [← vs1, abs_of_nonneg hTs0] at this
    rw [show val (a64F2S Th zh).2 = -(val (a64F2S Th zh).1 - (val Th + val zh)) by
      linarith only [vsum], abs_neg]
    linarith only [this, hTh1, hz1, le_abs_self (val zh)]
  -- `L`
  have hTla : |val Tl| ≤ 1 := by
    have := abs_le.1 hTl; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hTh1, hTh0]
  obtain ⟨fr1, e1, br1⟩ := rn_fma gR gr fTl aR ar hTla (by norm_num)
  obtain ⟨fr2, e2, br2⟩ := rn_fma fT fP fr1 bT bP br1 (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fs2 br2 (hs2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1))
    (by norm_num)
  obtain ⟨hE, hL⟩ := kz_real hQ0 hQt hTab hTl hz hzz hc hcb vsum hs2 e1 e2 e3
  have hA : |Real.arctan (val a)| = Real.arctan (val a) := abs_of_nonneg (by linarith only [hA0])
  refine ⟨fs1, fL, ?_, ?_, ?_, ?_⟩ <;> rw [hA]
  · exact hE
  · linarith only [hL, hA0]
  · linarith only [hA0]
  · linarith only [hA1]

/-- **The first stage below the table**, for `2^-28 ≤ a ≤ 1/252`. -/
theorem a64KZ0_spec {W : A64CRWords} (hI : A64CRInst W) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 28 ≤ val a) (h1 : val a ≤ 1 / 252) :
    ZNear (1 / 2 ^ 64) (a64KZ0 W a).1 (a64KZ0 W a).2 (Real.arctan (val a)) := by
  unfold a64KZ0
  dsimp only
  obtain ⟨f3, hc3⟩ := hI.c3
  obtain ⟨f5, hc5⟩ := hI.c5
  obtain ⟨f7, hc7⟩ := hI.c7
  obtain ⟨f9, hc9⟩ := hI.c9
  have hq0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hz1 : |val a| ≤ 1 / 127 := by rw [abs_of_pos hq0]; linarith only [h1]
  obtain ⟨fS, eS, bS⟩ := rn_mul fa fa hz1 hz1 (by norm_num)
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 3 → |c| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [this, h']
  have b3 := c1 hc3 (by norm_num); have b5 := c1 hc5 (by norm_num)
  have b7 := c1 hc7 (by norm_num); have b9 := c1 hc9 (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rn_mul fa fS hz1 bS (by norm_num)
  obtain ⟨fS2, eS2, bS2⟩ := rn_mul fS fS bS bS (by norm_num)
  obtain ⟨f97, e97, b97⟩ := rn_fma fS f9 f7 bS b9 b7 (by norm_num)
  obtain ⟨f53, e53, b53⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rn_fma fS2 f97 f53 bS2 b97 b53 (by norm_num)
  obtain ⟨hc, hcb⟩ := kz_poly hz1 hc3 hc5 hc7 hc9 eS eT eS2 e97 e53 eP
  obtain ⟨fL, eL, -⟩ := rn_mul fT fP bT bP (by norm_num)
  obtain ⟨hE, hL, hA⟩ := kz_real0 h0 h1 hc hcb eL
  have hA' : |Real.arctan (val a)| = Real.arctan (val a) :=
    abs_of_nonneg (le_trans (by positivity) hA)
  have hA1 := Mathri.Real.abs_arctan_le (val a)
  refine ⟨fa, fL, ?_, ?_, ?_, ?_⟩ <;> rw [hA']
  · exact hE
  · exact hL
  · exact le_trans (by norm_num) hA
  · rw [hA'] at hA1; linarith only [hA1, hz1]

end Mathri.Atan
