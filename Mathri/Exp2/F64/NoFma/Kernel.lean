/-
The kernel of the binary64 `exp2` without FMA (`Mathri.Exp2.e64nKer`): `e64Ker` with the table
product `T0[i0]·T1[i1]` computed without FMA (`e64nTT`):

    p  = hi(t0h, 27)·hi(t1h, 26)                                   exact
    pe = hi(t0h, 27)·(t1h - hi(t1h, 26)) + (t0h - hi(t0h, 27))·t1h  ≈ t0h·t1h - p
    u  = pe + (t0h·t1l + t0l·t1h)
    th = p + u,  tl = (p - th) + u                                 Fast2Sum, exact

`th + tl = p + u` is within `2^-71` of the product of the double-doubles (`e64nTT_spec`), inside
the `2^-70` the rest of the kernel's proof takes (`Mathri.Exp2.e64Fl`), so the kernel keeps
`exp2`'s bound, `37·2^-69` (`e64nKer_spec`).
-/
module

public import Mathri.Exp2.F64.Kernel
public import Mathri.Exp2.F64.Spec
public import Mathri.F64.Split
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The table product without FMA: `(th, tl)` with `th + tl ≈ (a + al)·(b + bl)`. -/
def e64nTT (a al b bl : Binary64) : Binary64 × Binary64 :=
  let p := hi a 27 * hi b 26
  let u := (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) + (a * bl + al * b)
  let th := p + u
  (th, (p - th) + u)

/-- The kernel without FMA: `(th, fl, sb)`. -/
def e64nKer (W : E64Words) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let s := x + d64 wSH64
  let z := x - (s - d64 wSH64)
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := e64nTT (tabF W.T0h (sb >>> 6)) (tabF W.T0l (sb >>> 6)) (tabF W.T1h sb) (tabF W.T1l sb)
  let P := d64 W.wC1 + (z * d64 W.wC2 + z * z * (d64 W.wC3 + z * d64 W.wC4))
  (t.1, t.1 * z * P + t.2, sb)

/-! ## The table product -/

/-- `p + u` against the product of the double-doubles, on real numbers. -/
private theorem e64nTT_real {a al b bl p pe m1 m2 m u : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 19785 / 10000) (hb1 : 1 ≤ b) (hb2 : b ≤ 101072 / 100000)
    (hal : |al| ≤ a / 2 ^ 53) (hbl : |bl| ≤ b / 2 ^ 53)
    (ep : |a * b - p| ≤ 1 / 2 ^ 23 * (|a| * |b|))
    (epe : |pe - (a * b - p)| ≤ 1 / 2 ^ 73 * (|a| * |b|) + 1 / 2 ^ 190)
    (em1 : |m1 - a * bl| ≤ 1 / 9007199254740992 * |a * bl| + 1 / 2 ^ 200)
    (em2 : |m2 - al * b| ≤ 1 / 9007199254740992 * |al * b| + 1 / 2 ^ 200)
    (em : |m - (m1 + m2)| ≤ 1 / 9007199254740992 * |m1 + m2| + 1 / 2 ^ 200)
    (eu : |u - (pe + m)| ≤ 1 / 9007199254740992 * |pe + m| + 1 / 2 ^ 200) :
    |p + u - (a + al) * (b + bl)| ≤ 1 / 2 ^ 71 ∧ 99 / 100 ≤ p ∧ p ≤ 2 ∧ |u| ≤ 1 / 2 ^ 20 ∧
      |pe| ≤ 1 / 2 ^ 21 ∧ |m| ≤ 1 / 2 ^ 50 := by
  have hab : a * b ≤ 19785 / 10000 * (101072 / 100000) :=
    mul_le_mul ha2 hb2 (by linarith only [hb1]) (by norm_num)
  have hab1 : 1 ≤ a * b := by nlinarith only [ha1, hb1]
  have hAB : |a| * |b| = a * b := by
    rw [abs_of_pos (by linarith only [ha1]), abs_of_pos (by linarith only [hb1])]
  rw [hAB] at ep epe
  have habl : |a * bl| ≤ a * b / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < a by linarith only [ha1])]
    calc a * |bl| ≤ a * (b / 2 ^ 53) := mul_le_mul_of_nonneg_left hbl (by linarith only [ha1])
      _ = a * b / 2 ^ 53 := by ring
  have halb : |al * b| ≤ a * b / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < b by linarith only [hb1])]
    calc |al| * b ≤ a / 2 ^ 53 * b := mul_le_mul_of_nonneg_right hal (by linarith only [hb1])
      _ = a * b / 2 ^ 53 := by ring
  have hm1 := abs_le_of_sub em1
  have hm2 := abs_le_of_sub em2
  have hm12 : |m1 + m2| ≤ 1 / 2 ^ 51 := (abs_add_le _ _).trans (by
    linarith only [hm1, hm2, habl, halb, hab])
  have hma : |m| ≤ 1 / 2 ^ 50 := by have := abs_le_of_sub em; linarith only [this, hm12]
  have hd := abs_le.1 ep
  have hpe : |pe| ≤ 1 / 2 ^ 21 := by
    have := abs_le_of_sub epe
    have h2 : |a * b - p| ≤ 2 / 2 ^ 23 := by linarith only [ep, hab]
    linarith only [this, h2, hab]
  have hpm : |pe + m| ≤ 1 / 2 ^ 21 + 1 / 2 ^ 50 := (abs_add_le _ _).trans (by
    linarith only [hpe, hma])
  have hua : |u| ≤ 1 / 2 ^ 20 := by have := abs_le_of_sub eu; linarith only [this, hpm]
  have halbl : |al * bl| ≤ a / 2 ^ 53 * (b / 2 ^ 53) := pm hal hbl
  have hab4 : a / 2 ^ 53 * (b / 2 ^ 53) = a * b / 2 ^ 106 := by ring
  refine ⟨?_, by linarith only [hd.1, hd.2, hab, hab1], by linarith only [hd.1, hd.2, hab, hab1],
    hua, hpe, hma⟩
  have e : p + u - (a + al) * (b + bl) = (u - (pe + m)) + (pe - (a * b - p)) +
      (m - (m1 + m2)) + (m1 - a * bl) + (m2 - al * b) - al * bl := by ring
  rw [e]
  have s1 := abs_sub ((u - (pe + m)) + (pe - (a * b - p)) + (m - (m1 + m2)) + (m1 - a * bl) +
    (m2 - al * b)) (al * bl)
  have s2 := abs_add4 ((u - (pe + m)) + (pe - (a * b - p))) (m - (m1 + m2)) (m1 - a * bl)
    (m2 - al * b)
  have s3 := abs_add_le (u - (pe + m)) (pe - (a * b - p))
  linarith only [s1, s2, s3, eu, epe, em, em1, em2, hpm, hm12, habl, halb, halbl, hab4, hab]

/-- `p + u` rounds to at least `1` and at most `2`. -/
private theorem e64n_th_range {v : ℝ} (h1 : 1 - 1 / 2 ^ 60 ≤ v) (h2 : v ≤ 2) :
    1 ≤ Model.roundAt fmt v ∧ Model.roundAt fmt v ≤ 2 := by
  have r1 := round_nearest (onGrid_int 1 (by norm_num)) v
  have r2 := round_nearest (onGrid_int 2 (by norm_num)) v
  rw [Int.cast_one] at r1
  rw [Int.cast_ofNat] at r2
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 1 v with hv | hv
    · rw [abs_of_nonpos (a := 1 - v) (by linarith only [hv])] at r1
      have b := neg_abs_le (Model.roundAt fmt v - v)
      linarith only [b, r1]
    · rw [abs_of_pos (a := 1 - v) (by linarith only [hv])] at r1
      have b := neg_abs_le (Model.roundAt fmt v - v)
      have lo : 1 - 1 / 2 ^ 59 ≤ Model.roundAt fmt v := by linarith only [b, r1, h1]
      have hi' : Model.roundAt fmt v ≤ 1 := by
        have := le_abs_self (Model.roundAt fmt v - v); linarith only [this, r1]
      by_contra hc
      push Not at hc
      have := grid_eq_pow (j := 0) (onGrid_roundAt v)
        (by rw [zpow_zero]; linarith only [lo]) (by rw [zpow_zero]; linarith only [hi'])
      rw [zpow_zero] at this
      linarith only [this, hc]
  · rw [abs_of_nonneg (a := 2 - v) (by linarith only [h2])] at r2
    have := le_abs_self (Model.roundAt fmt v - v); linarith only [this, r2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The table product without FMA**: `th + tl` within `2^-71` of `(a + al)·(b + bl)`, with
`th` in `[1, 2]` and `tl` at most half an ulp of it. -/
private theorem e64nTT_spec {a al b bl : Binary64} (fa : Fin64 a) (fal : Fin64 al) (fb : Fin64 b)
    (fbl : Fin64 bl) (ha1 : 1 ≤ val a) (ha2 : val a ≤ 19785 / 10000) (hb1 : 1 ≤ val b)
    (hb2 : val b ≤ 101072 / 100000) (hal : |val al| ≤ val a / 2 ^ 53)
    (hbl : |val bl| ≤ val b / 2 ^ 53)
    (hT : 1 - 1 / 2 ^ 72 ≤ (val a + val al) * (val b + val bl)) :
    Fin64 (e64nTT a al b bl).1 ∧ Fin64 (e64nTT a al b bl).2 ∧ 1 ≤ val (e64nTT a al b bl).1 ∧
      val (e64nTT a al b bl).1 ≤ 2 ∧
      |val (e64nTT a al b bl).2| ≤ (1 + 2 * val (e64nTT a al b bl).1) / 2 ^ 53 + 1 / 2 ^ 100 ∧
      |val (e64nTT a al b bl).1 + val (e64nTT a al b bl).2 -
        (val a + val al) * (val b + val bl)| ≤ 1 / 2 ^ 71 := by
  simp only [e64nTT]
  have haa : |val a| ≤ 2 := by rw [abs_of_pos (by linarith only [ha1])]; linarith only [ha2]
  have hba : |val b| ≤ 2 := by rw [abs_of_pos (by linarith only [hb1])]; linarith only [hb2]
  have hala : |val al| ≤ 1 := hal.trans (by linarith only [ha2])
  have hbla : |val bl| ≤ 1 := hbl.trans (by linarith only [hb2])
  obtain ⟨fp, fpe, ep, epe⟩ := nf_prod2 fa fb
    (by rw [abs_of_pos (by linarith only [ha1])]; linarith only [ha1]) haa
    (Or.inr (by rw [abs_of_pos (by linarith only [hb1])]; linarith only [hb1]))
    (hba.trans (by norm_num))
  set p := hi a 27 * hi b 26 with hpd
  set pe := hi a 27 * (b - hi b 26) + (a - hi a 27) * b with hped
  have hAB : |val a| * |val b| ≤ 4 := by
    have := mul_le_mul haa hba (abs_nonneg _) (by norm_num); linarith only [this]
  have hpe1 : |val pe| ≤ 1 := by
    have h1 := abs_le_of_sub epe
    have h2 : |val a * val b - val p| ≤ 4 / 2 ^ 23 := by
      have := mul_le_mul_of_nonneg_left hAB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 23)
      linarith only [ep, this]
    have h3 : 1 / 2 ^ 73 * (|val a| * |val b|) ≤ 4 / 2 ^ 73 := by
      have := mul_le_mul_of_nonneg_left hAB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 73)
      linarith only [this]
    linarith only [h1, h2, h3]
  obtain ⟨fm1, em1, am1⟩ := rn_mul fa fbl haa hbla (by norm_num)
  obtain ⟨fm2, em2, am2⟩ := rn_mul fal fb hala hba (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_add fm1 fm2 am1 am2 (by norm_num)
  obtain ⟨fu, eu, au⟩ := rn_add fpe fm hpe1 am (by norm_num)
  obtain ⟨hR, hp1, hp2, hua, -, -⟩ := e64nTT_real ha1 ha2 hb1 hb2 hal hbl ep epe (weaken_η em1)
    (weaken_η em2) (weaken_η em) (weaken_η eu)
  set u' := pe + (a * bl + al * b) with hud
  -- `th = RN(p + u)`
  have hpa : |val p| ≤ 2 := by rw [abs_of_pos (by linarith only [hp1])]; exact hp2
  obtain ⟨fth, eth, -⟩ := rn_add fp fu hpa (hua.trans (show (1 : ℝ) / 2 ^ 20 ≤ 1 by norm_num))
    (by norm_num)
  have vth := add_val fth
  set th := p + u' with hthd
  have hTb : (val a + val al) * (val b + val bl) ≤ 19998 / 10000 := by
    have h1 : val a + val al ≤ 19785 / 10000 * (1 + 1 / 2 ^ 53) := by
      have := (abs_le.1 hal).2; linarith only [this, ha2]
    have h2 : val b + val bl ≤ 101072 / 100000 * (1 + 1 / 2 ^ 53) := by
      have := (abs_le.1 hbl).2; linarith only [this, hb2]
    have h0 : 0 ≤ val b + val bl := by have := (abs_le.1 hbl).1; linarith only [this, hb1, hb2]
    have := mul_le_mul h1 h2 h0 (by norm_num)
    linarith only [this]
  have hv := abs_le.1 hR
  obtain ⟨hth1, hth2⟩ := e64n_th_range (v := val p + val u')
    (by linarith only [hv.1, hT]) (by linarith only [hv.2, hTb])
  rw [← vth] at hth1 hth2
  -- `p - th` and `tl = (p - th) + u`, exact
  have mp : IsMul (-53) (val p) :=
    isMul_half (onGrid_val fp) (by rw [abs_of_pos (by linarith only [hp1])]; linarith only [hp1])
  have mth : IsMul (-53) (val th) :=
    isMul_half (onGrid_val fth) (by rw [abs_of_pos (by linarith only [hth1])]; linarith only [hth1])
  have hv0 : |val p + val u'| = val p + val u' :=
    abs_of_pos (by linarith only [hv.1, hT])
  have hthr : |val th - (val p + val u')| ≤
      1 / 9007199254740992 * (val p + val u') + 1 / 2 ^ 200 := by
    have := rnd200 (val p + val u'); rw [hv0] at this; rw [vth]; exact this
  have hthe : |val th - (val p + val u')| ≤ 1 / 2 ^ 51 := by
    linarith only [hthr, hv.2, hTb]
  have hpt : |val p - val th| ≤ 1 / 2 ^ 19 := by
    rw [show val p - val th = -(val th - (val p + val u')) - val u' by ring]
    have h := abs_sub (-(val th - (val p + val u'))) (val u')
    rw [abs_neg] at h
    linarith only [h, hthe, hua]
  have gpt : OnGrid (val p - val th) :=
    onGrid_isMul (K := -53) (by norm_num) (mp.sub mth) hpt (by norm_num)
  have fpt : Fin64 (p - th) := sub_fin fp fth (le_2_1023 (by linarith only [hpt]))
  have vpt : val (p - th) = val p - val th := sub_exact fpt gpt
  have gtl : OnGrid (val p - val th + val u') := by
    rw [show val p - val th + val u' = val p + val u' - val th by ring, vth]
    exact add_err_onGrid (onGrid_val fp) (onGrid_val fu)
  have ftl : Fin64 ((p - th) + u') :=
    add_fin fpt fu (le_2_1023 (by
      rw [vpt]; have := abs_add_le (val p - val th) (val u'); linarith only [this, hpt, hua]))
  have vtl : val ((p - th) + u') = val p - val th + val u' := by
    rw [add_exact ftl (by rw [vpt]; exact gtl), vpt]
  refine ⟨fth, ftl, hth1, hth2, ?_, ?_⟩
  · rw [vtl, show val p - val th + val u' = -(val th - (val p + val u')) by ring, abs_neg]
    have : val p + val u' ≤ val th + 1 / 2 ^ 51 := by
      have := (abs_le.1 hthe).1; linarith only [this]
    linarith only [hthr, this, hth1]
  · rw [vtl, show val th + (val p - val th + val u') = val p + val u' by ring]
    exact hR

/-- `1 - 2^-100 ≤ A` when `A` is within `A/2^100` of a value at least `1`. -/
private theorem e64n_dd_ge {A T : ℝ} (hT : 1 ≤ T) (h : |A - T| ≤ A / 2 ^ 100) :
    1 - 1 / 2 ^ 100 ≤ A := by
  have := (abs_le.1 h).1; linarith only [this, hT]

/-- The table product of the kernel without FMA: `e64Tab_prod` within `2^-70`. -/
theorem e64nTab_prod {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) {i0 i1 : ℕ}
    (hi0 : i0 < 64) (hi1 : i1 < 64) :
    Fin64 (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 ∧
      Fin64 (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).2 ∧
      1 ≤ val (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 ∧
      val (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 ≤ 2 ∧
      |val (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).2| ≤
        (1 + 2 * val (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1)
          (tabW W.T1l i1)).1) / 2 ^ 53 + 1 / 2 ^ 100 ∧
      |val (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 +
        val (e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).2 -
        (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)| ≤ 1 / 2 ^ 70 := by
  obtain ⟨-, -, hT0⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨-, -, hT1⟩ := e64Tab_spec (by norm_num) hI.tab1
  obtain ⟨fa, fal, ha1, ha2, hal, hA⟩ := hT0 i0 hi0
  obtain ⟨fb, fbl, hb1, hb2, hbl, hB⟩ := hT1 i1 hi1
  push_cast at ha2 hb2 hA hB
  have g0 : (1 : ℝ) ≤ 2 ^ ((i0 : ℝ) / 64) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have g1 : (1 : ℝ) ≤ 2 ^ ((i1 : ℝ) / 4096) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hala := abs_le.1 hal
  have hbla := abs_le.1 hbl
  have hA1 := e64n_dd_ge g0 hA
  have hB1 := e64n_dd_ge g1 hB
  have hT : 1 - 1 / 2 ^ 72 ≤ (val (tabW W.T0h i0) + val (tabW W.T0l i0)) *
      (val (tabW W.T1h i1) + val (tabW W.T1l i1)) := by
    have := mul_le_mul hA1 hB1 (by norm_num) (by linarith only [hA1])
    linarith only [this]
  obtain ⟨f1, f2, h1, h2, htl, hH⟩ := e64nTT_spec fa fal fb fbl ha1 ha2 hb1 hb2 hal hbl hT
  refine ⟨f1, f2, h1, h2, htl, ?_⟩
  have hTT := e64TT (by linarith only [ha1, hala.1, ha2]) (by linarith only [ha2, hala.2, ha1])
    (by linarith only [hb1, hbla.1, hb2]) (by linarith only [hb2, hbla.2, hb1]) hA hB
  refine (abs_sub_le _ ((val (tabW W.T0h i0) + val (tabW W.T0l i0)) *
    (val (tabW W.T1h i1) + val (tabW W.T1l i1))) _).trans ?_
  linarith only [hH, hTT]

/-! ## The kernel -/

/-- **The kernel without FMA** keeps the promise of `e64Ker` (`E64KerSpec`). -/
theorem e64nKer_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) {x : Binary64}
    (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024 + 1 / 8192) :
    ∃ ie : ℤ, val x - 1 + 1 / 8192 ≤ ie ∧ ie ≤ val x + 1 / 8192 ∧
      ((e64nKer W x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (e64nKer W x).1 ∧ Fin64 (e64nKer W x).2.1 ∧
      |val (e64nKer W x).1 + val (e64nKer W x).2.1 - (2 : ℝ) ^ (val x - ie)| ≤
        37 / 2 ^ 69 * (2 : ℝ) ^ (val x - ie) ∧
      |val (e64nKer W x).2.1| ≤ (2 : ℝ) ^ (val x - ie) / 2 ^ 12 := by
  obtain ⟨k, hk1, hk2, hzf, hzv, hkX, hmod⟩ := e64_red hx hlo hhi
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (x + d64 wSH64)) k hk1 hk2 hmod
  obtain ⟨hl0, hl1, -⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨hl0', hl1', -⟩ := e64Tab_spec (by norm_num) hI.tab1
  set z := x - (x + d64 wSH64 - d64 wSH64) with hzd
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH64)) with hsbd
  have t0 : tabF W.T0h (sb >>> 6) = tabW W.T0h i0 := by unfold tabF; rw [hl0, hx0]
  have t0' : tabF W.T0l (sb >>> 6) = tabW W.T0l i0 := by unfold tabF; rw [hl1, hx0]
  have t1 : tabF W.T1h sb = tabW W.T1h i1 := by unfold tabF; rw [hl0', hx1]
  have t1' : tabF W.T1l sb = tabW W.T1l i1 := by unfold tabF; rw [hl1', hx1]
  set t := e64nTT (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1) with htd
  set P := d64 W.wC1 + (z * d64 W.wC2 + z * z * (d64 W.wC3 + z * d64 W.wC4)) with hPd
  have hK : e64nKer W x = (t.1, t.1 * z * P + t.2, sb) := by
    simp only [e64nKer]; rw [t0, t0', t1, t1']
  rw [hK]
  dsimp only
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := e64nTab_prod hI hi0 hi1
  have hz : |val z| ≤ 1 / 8192 := by rw [hzv]; exact hkX
  obtain ⟨fP, hPP, hPa, hE⟩ := e64Poly_round hI hzf hz
  obtain ⟨ffl, hfl, hfla⟩ := e64Fl fth ftl hzf fP h1 h2 htl hH hz hPP hPa hE
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + val z := by
    rw [hzv, hkr]; ring
  have h2X : (2 : ℝ) ^ (val x - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + ((2 : ℝ) ^ val z - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add]; ring
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hk3, hk4⟩ := abs_le.1 hkX
  refine ⟨ie, ?_, ?_, hsc, fth, ffl, ?_, ?_⟩
  · linarith only [hk4, hkr, hi0r, hi1r]
  · linarith only [hk3, hkr, hi0p, hi1p]
  · rw [h2X]; exact hfl
  · rw [h2X]; exact hfla

/-- The kernel without FMA meets `E64KerOK`. -/
theorem e64nKer_ok {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) {x : Binary64}
    (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024) :
    E64KerOK (val x) (e64nKer W x) := by
  obtain ⟨ie, h1, h2, h3, h4, h5, h6, h7⟩ := e64nKer_spec hI hx hlo (by linarith only [hhi])
  have := Mathri.Real.two_rpow_pos (val x - ie)
  exact ⟨ie, by linarith only [h1], by linarith only [h2], h3, h4, h5,
    h6.trans (by linarith only [this]), h7⟩

end Mathri.Exp2
