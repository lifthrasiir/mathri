/-
The table branch of the extended binary64 `atan_cr` core with FMA (`Mathri.Atan.a64KX`) as a
binary64 program: `n = a - t` and `1 - dh` exact, every other operation finite and within
`u·|exact| + η`, then `Mathri.Atan.kx_quot` (the quotient), `Mathri.Atan.k2B_c` (the polynomial),
the exact Fast2Sum (`Mathri.Atan.f2s_spec`) and `Mathri.Atan.kx_real`: the result passes into
Ziv's test around `arctan a` (`a64KX_spec`), given the table point (`Mathri.Atan.a64TWX_spec`)
and the entries (`Mathri.Atan.a64X_tab`).
-/
module

public import Mathri.Atan.F64.CR.XFn
public import Mathri.Atan.F64.CR.FastInst
public import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Atan.F64.CR.XKerQ
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.FastKerE
import Mathri.Atan.F64.RedEFT
import Mathri.Atan.F64.CoreW
import Mathri.F64.Exact
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin Mathri.NoFma FloatLib.Floats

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
/-- **The table branch** `a64KX W Th Tl a` on the extended table, for
`2^-8·(1 + 2^-7) ≤ a < 255`. -/
theorem a64KX_spec {W : A64CRWords} (hI : A64CRInst W) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 56 ≤ val a) (hb : ¬ (bits64 a).toNat < wTay2)
    (hb1 : (bits64 a).toNat < wX255) :
    ZivIn (a64KX W F64.XData.Th F64.XData.Tl a) (Real.arctan (val a)) := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := a64X_tab hk
  have eH : a64Tab F64.XData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Th.getD k 0).toNat := hidx _ a64X_lenH
  have eL : a64Tab F64.XData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Tl.getD k 0).toNat := hidx _ a64X_lenL
  dsimp only [a64KX]
  rw [eH, eL]
  generalize d64 (F64.XData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.XData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  obtain ⟨f3, hc3⟩ := hI.c3
  obtain ⟨f5, hc5⟩ := hI.c5
  obtain ⟨f7, hc7⟩ := hI.c7
  obtain ⟨f9, hc9⟩ := hI.c9
  obtain ⟨f11, hc11⟩ := hI.c11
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
  -- `q = RN(zh·dl)`, `r = RN(r1 - q)`, `zl = RN(R·r)`
  obtain ⟨gq, eq, aq⟩ := rn_mul gzh gdl azh adl (by norm_num)
  generalize zh * dl = q at *
  obtain ⟨gr, er, ar⟩ := rn_sub gr1 gq ar1 aq (by norm_num)
  generalize r1 - q = r at *
  obtain ⟨gzl, ezl, azl⟩ := rn_mul gR gr aR ar (by norm_num)
  generalize R * r = zl at *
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
    (weaken_η eq) (weaken_η er) (weaken_η ezl)
  obtain ⟨hTh0, hTh1, hzT, hz1, hA0, hA1⟩ := kx_pre hQ0 hQt hTab hTl hz
  clear eq er ezl edl edh ed' edl' eR er1 ezh
  -- `c`
  obtain ⟨fS, eS, bS⟩ := rn_mul gzh gzh hz1 hz1 (by norm_num)
  have cb3 := abs_le_of_sub hc3; have cb5 := abs_le_of_sub hc5; have cb7 := abs_le_of_sub hc7
  have cb9 := abs_le_of_sub hc9; have cb11 := abs_le_of_sub hc11
  have k3 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
  have k5 : |(1 / 5 : ℝ)| = 1 / 5 := by norm_num
  have k7 : |(-1 / 7 : ℝ)| = 1 / 7 := by norm_num
  have k9 : |(1 / 9 : ℝ)| = 1 / 9 := by norm_num
  have k11 : |(-1 / 11 : ℝ)| = 1 / 11 := by norm_num
  obtain ⟨fb11, eb11, bb11⟩ := rn_mul fS f11 bS (B := 1) (by linarith only [cb11, k11])
    (by norm_num)
  obtain ⟨fa9, ea9, ba9⟩ := rn_add f9 fb11 (A := 1) (by linarith only [cb9, k9]) bb11 (by norm_num)
  obtain ⟨fb9, eb9, bb9⟩ := rn_mul fS fa9 bS ba9 (by norm_num)
  obtain ⟨fa7, ea7, ba7⟩ := rn_add f7 fb9 (A := 1) (by linarith only [cb7, k7]) bb9 (by norm_num)
  obtain ⟨fb7, eb7, bb7⟩ := rn_mul fS fa7 bS ba7 (by norm_num)
  obtain ⟨fa5, ea5, ba5⟩ := rn_add f5 fb7 (A := 1) (by linarith only [cb5, k5]) bb7 (by norm_num)
  obtain ⟨fb5, eb5, bb5⟩ := rn_mul fS fa5 bS ba5 (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rn_add f3 fb5 (A := 1) (by linarith only [cb3, k3]) bb5 (by norm_num)
  obtain ⟨fm, em, bm⟩ := rn_mul fS fP bS bP (by norm_num)
  obtain ⟨fc, ec, bc⟩ := rn_mul gzh fm hz1 bm (by norm_num)
  obtain ⟨hc, hcb⟩ := k2B_c hz1 hc3 hc5 hc7 hc9 hc11 eS eb11 ea9 eb9 ea7 eb7 ea5 eb5 eP em ec
  generalize zh * (zh * zh * (d64 W.wC3 + zh * zh * (d64 W.wC5 + zh * zh * (d64 W.wC7 +
    zh * zh * (d64 W.wC9 + zh * zh * d64 W.wC11))))) = c at *
  clear eS eb11 ea9 eb9 ea7 eb7 ea5 eb5 eP em ec bS bb11 ba9 bb9 ba7 bb7 ba5 bb5 bP bm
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
  obtain ⟨fr1, e1, br1⟩ := rn_add gzl fc azl bc (by norm_num)
  have hTla : |val Tl| ≤ 1 := by
    have := abs_le.1 hTl; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hTh1, hTh0]
  obtain ⟨fr2, e2, br2⟩ := rn_add fTl fr1 hTla br1 (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fs2 fr2 (hs2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)) br2
    (by norm_num)
  obtain ⟨hE, hL⟩ := kx_real hQ0 hQt hTab hTl hz hzz hc hcb vsum hs2 e1 e2 e3
  have hA : |Real.arctan (val a)| = Real.arctan (val a) := abs_of_nonneg (by linarith only [hA0])
  refine ⟨fs1, fL, ?_, ?_, ?_, ?_⟩ <;> rw [hA]
  · linarith only [hE, hA0]
  · linarith only [hL]
  · linarith only [hA0]
  · linarith only [hA1]

end Mathri.Atan
