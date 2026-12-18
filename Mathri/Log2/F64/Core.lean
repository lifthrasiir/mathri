/-
log2's body (`Mathri.Log2.l64BodyM`) on real numbers, for any exact product error `P` and any
middle that keeps `L64MidOK` (`l64BodyM_ok`): the steps before the middle (`zr`, `zl`, `wh`, `uu`,
`ul`, `p1h`, `p1e`, `th`, `t1`) and after it (`h`, `e`, `l`) are those of both bodies, and
`Mathri.Log2.l64_err_real` sums the errors. `l64BodyP_ok` (without FMA in the middle) and
`l64Body_ok` (with FMA) follow from `l64Mid0_ok` and `l64MidF_ok`.
-/
module

public import Mathri.Log2.F64.Kernel
import Mathri.Log2.F64.Mid
import Mathri.Log2.F64.MidF
import Mathri.F64.Err
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The body's first steps: `zr + zl = z·R` exactly and `wh = zr - 1` exactly. -/
private theorem l64CoreW {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P)
    {z r zr zl wh : Binary64} (fz : Fin64 z) (fr : Fin64 r)
    (hz7 : 7 / 10 ≤ val z) (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r)
    (hnr : ∃ n : ℤ, val r = n / 2 ^ 28) (hwb : |val z * val r - 1| ≤ 1 / 256)
    (dzr : z * r = zr) (dzl : P z r zr = zl) (dwh : zr - d64 wOne64 = wh) :
    Fin64 zr ∧ Fin64 zl ∧ Fin64 wh ∧ val zl = val z * val r - val zr ∧
      val zr = Model.roundAt fmt (val z * val r) ∧ val wh = val zr - 1 ∧
      |val zl| ≤ 1 / 2 ^ 52 ∧ val wh + val zl = val z * val r - 1 ∧ |val wh| ≤ 1 / 255 ∧
      (val wh = 0 ∨ 1 / 2 ^ 53 ≤ |val wh|) ∧ (val wh = 0 ∨ 1 / 2 ^ 60 ≤ |val wh|) := by
  have hη := η_le
  -- `zr + zl = z·R`
  obtain ⟨nr, hnr⟩ := hnr
  have hzr2 : |val z * val r| ≤ 2 := by
    have h := abs_le_of_sub hwb; rw [abs_one] at h; linarith only [h]
  have hr28 : 1 / 2 ^ 60 ≤ |val r| := by
    rw [abs_of_pos hr0, hnr]
    have : (0 : ℝ) < nr := by
      have := hr0; rw [hnr] at this
      exact (div_pos_iff_of_pos_right (by norm_num)).1 this
    have h1 : (1 : ℝ) ≤ nr := by
      have : (0 : ℤ) < nr := by exact_mod_cast this
      exact_mod_cast this
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h1]
  have hz8 : |val z| ≤ 8 := by rw [abs_of_pos (by linarith only [hz7])]; linarith only [hz15]
  have hr8 : |val r| ≤ 8 := by
    have h1 := mul_le_mul_of_nonneg_left hz7 hr0.le
    have h2 := le_abs_self (val z * val r)
    rw [abs_of_pos hr0]; linarith only [h1, h2, hzr2]
  obtain ⟨fzr, fzl, vzl⟩ := hP fz fr hz8 hr8 (hzr2.trans (by norm_num))
    (Or.inr ⟨by rw [abs_of_pos (by linarith only [hz7])]; linarith only [hz7], hr28⟩)
  have vzr := mul_val fzr
  rw [dzr] at fzr fzl vzl vzr
  rw [dzl] at fzl vzl
  have ezr := re_of vzr
  have hzl : |val zl| ≤ 1 / 2 ^ 52 := by
    rw [vzl, abs_sub_comm]
    have h1 : |val z * val r| ≤ 257 / 256 := by
      have h := abs_le_of_sub hwb; rw [abs_one] at h; linarith only [h]
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ezr, this]
  -- `wh = zr - 1`
  obtain ⟨fone, vone⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at vone
  have hzrb : |val zr - 1| ≤ 1 / 256 + 1 / 2 ^ 52 := by
    have e : val zr - 1 = (val z * val r - 1) - val zl := by rw [vzl]; ring
    rw [e]; exact (abs_sub _ _).trans (by linarith only [hwb, hzl])
  obtain ⟨fwh, vwh, hwh0⟩ := l64_sub1 fzr fone vone (by linarith [(abs_le.1 hzrb).1])
    (by linarith [(abs_le.1 hzrb).2])
  rw [dwh] at fwh vwh
  rw [← vwh] at hwh0
  have hw : val wh + val zl = val z * val r - 1 := by rw [vwh, vzl]; ring
  have hwhb : |val wh| ≤ 1 / 255 := by rw [vwh]; linarith only [hzrb]
  have hwh60 : val wh = 0 ∨ 1 / 2 ^ 60 ≤ |val wh| := by
    rcases hwh0 with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  exact ⟨fzr, fzl, fwh, vzl, vzr, vwh, hzl, hw, hwhb, hwh0, hwh60⟩

set_option maxRecDepth 8000 in
/-- The body's next steps: `uu + ul = C2h·wh` exactly and `p1h + p1e = C1h + uu` exactly. -/
private theorem l64CoreP1 {W : L64Words} {P : Binary64 → Binary64 → Binary64 → Binary64}
    (hP : L64TP P) {wh uu ul p1h p1e : Binary64} (fwh : Fin64 wh)
    (f1h : Fin64 (d64 W.wC1h)) (f2h : Fin64 (d64 W.wC2h))
    (hc1 : 1 ≤ val (d64 W.wC1h)) (b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000)
    (hc2 : 1 / 2 ≤ |val (d64 W.wC2h)|) (b2h : |val (d64 W.wC2h)| ≤ 3 / 4)
    (hwhb : |val wh| ≤ 1 / 255) (hwh60 : val wh = 0 ∨ 1 / 2 ^ 60 ≤ |val wh|)
    (duu : d64 W.wC2h * wh = uu) (dul : P (d64 W.wC2h) wh uu = ul)
    (dp1h : d64 W.wC1h + uu = p1h) (dp1e : (d64 W.wC1h - p1h) + uu = p1e) :
    Fin64 uu ∧ Fin64 ul ∧ Fin64 p1h ∧ Fin64 p1e ∧
      RE (val uu) (val (d64 W.wC2h) * val wh) ∧ val uu + val ul = val (d64 W.wC2h) * val wh ∧
      RE (val p1h) (val (d64 W.wC1h) + val uu) ∧ val p1h + val p1e = val (d64 W.wC1h) + val uu ∧
      (|val p1h| ≤ 1447 / 1000 ∧ 1 / 2 ≤ |val p1h|) ∧ |val p1e| ≤ 1 ∧ |val ul| ≤ 1 := by
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  -- `uu + ul = C2h·wh`
  obtain ⟨fuu, ful, vul⟩ := hP f2h fwh (b2h.trans (by norm_num)) (hwp1.trans (by norm_num)) (by
      rw [abs_mul]
      exact (mul_le_mul b2h hwp1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by
      rcases hwh60 with h | h
      · left; rw [h, mul_zero]
      · right; exact ⟨le_trans (by norm_num) hc2, h⟩)
  have euu := re_of (mul_val fuu)
  rw [duu] at fuu ful vul euu
  rw [dul] at ful vul
  have hul : val uu + val ul = val (d64 W.wC2h) * val wh := by rw [vul]; ring
  have hCW : |val (d64 W.wC2h) * val wh| ≤ 3 / 4 * (1 / 255) := pm b2h hwhb
  obtain ⟨euu', buu⟩ := fk_err euu hCW
  have huub : |val uu| ≤ 3 / 1000 := by linarith only [buu]
  have hulb : |val ul| ≤ 1 := by
    rw [show val ul = -(val uu - val (d64 W.wC2h) * val wh) by linarith only [hul], abs_neg]
    linarith only [euu']
  -- `p1h + p1e = C1h + uu`
  have fp1h : Fin64 (d64 W.wC1h + uu) := add_fin f1h fuu
    ((abs_add_le _ _).trans (by linarith [show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have fd : Fin64 (d64 W.wC1h - (d64 W.wC1h + uu)) := sub_fin f1h fp1h (by
    have e := re_of (add_val fp1h)
    have h1 := abs_sub (val (d64 W.wC1h)) (val (d64 W.wC1h + uu))
    have h2 := abs_le_of_sub e
    have h3 := fk_abs_add b1h huub
    linarith only [h1, h2, h3, b1h, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hc1pos : (0 : ℝ) < val (d64 W.wC1h) := by linarith only [hc1]
  have vd := fk_f2s fp1h f1h fd (by rw [abs_of_pos hc1pos]; linarith only [huub, hc1])
    (Or.inr (by rw [abs_of_pos hc1pos]; linarith only [hc1]))
  have vp1h := add_val fp1h
  have hgp1e : OnGrid (val (d64 W.wC1h - (d64 W.wC1h + uu)) + val uu) := by
    rw [vd, vp1h, show val (d64 W.wC1h) - Model.roundAt fmt (val (d64 W.wC1h) + val uu) + val uu =
      val (d64 W.wC1h) + val uu - Model.roundAt fmt (val (d64 W.wC1h) + val uu) by ring]
    exact add_err_onGrid (onGrid_val f1h) (onGrid_val fuu)
  rw [dp1h] at fp1h fd vd vp1h hgp1e
  have ep1 := re_of vp1h
  have hp : |val (d64 W.wC1h) + val uu| ≤ 1443 / 1000 + 3 / 1000 := fk_abs_add b1h huub
  obtain ⟨ep1', bp1⟩ := fk_err ep1 hp
  have hp1b : |val p1h| ≤ 1447 / 1000 ∧ 1 / 2 ≤ |val p1h| := by
    refine ⟨by linarith only [bp1], ?_⟩
    have h1 := abs_sub_abs_le_abs_sub (val (d64 W.wC1h) + val uu) (val p1h)
    rw [abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub (val (d64 W.wC1h)) (-val uu)
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hc1pos] at h2
    linarith only [h1, h2, ep1', huub, hc1]
  have fp1e : Fin64 ((d64 W.wC1h - p1h) + uu) := add_fin fd fuu (by
    rw [vd]; refine (abs_add_le _ _).trans ?_
    have h1 := abs_sub (val (d64 W.wC1h)) (val p1h)
    linarith only [h1, b1h, hp1b.1, huub, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vp1e : val ((d64 W.wC1h - p1h) + uu) = val (d64 W.wC1h) + val uu - val p1h := by
    rw [add_exact fp1e hgp1e, vd]; ring
  rw [dp1e] at fp1e vp1e
  have hp1 : val p1h + val p1e = val (d64 W.wC1h) + val uu := by rw [vp1e]; ring
  have hp1eb : |val p1e| ≤ 1 := by
    rw [show val p1e = -(val p1h - (val (d64 W.wC1h) + val uu)) by rw [vp1e]; ring, abs_neg]
    linarith only [ep1']
  exact ⟨fuu, ful, fp1h, fp1e, euu, hul, ep1, hp1, hp1b, hp1eb, hulb⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- The body of the kernel on named steps. -/
private theorem l64CoreM {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P)
    {mid : L64Words → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64}
    (hM : L64MidOK mid W c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {z r s0 ll zr zl wh uu ul p1h p1e th t1 tl h e f l : Binary64}
    (fz : Fin64 z) (fr : Fin64 r) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hz7 : 7 / 10 ≤ val z) (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r)
    (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256)
    (hsg : ∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) (hsb : |val s0| ≤ 1100)
    (hll : |val ll| ≤ 1 / 2 ^ 43)
    (dzr : z * r = zr) (dzl : P z r zr = zl) (dwh : zr - d64 wOne64 = wh)
    (duu : d64 W.wC2h * wh = uu) (dul : P (d64 W.wC2h) wh uu = ul)
    (dp1h : d64 W.wC1h + uu = p1h) (dp1e : (d64 W.wC1h - p1h) + uu = p1e)
    (dth : wh * p1h = th) (dt1 : P wh p1h th = t1) (dtl : mid W wh zl p1h p1e ul t1 = tl)
    (dh : s0 + th = h) (de : (s0 - h) + th = e) (df : e + tl = f) (dl : f + ll = l) :
    Fin64 h ∧ Fin64 l ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |val h + val l - (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          25 * |val z * val r - 1| / 2 ^ 69 + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 104 +
            |val ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
        |val l| ≤ |val s0 + th| / 2 ^ 52 + |val z * val r - 1| / 2 ^ 14 +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z * val r = 1 → val h = val s0 ∧ val l = val ll) := by
  obtain ⟨hc1h0, hc1h, hc1l, hc2h0, hc2h, hc2l, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1h, -⟩, d2h⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hdec
  obtain ⟨f1h, v1h⟩ := of_decodes d1h
  obtain ⟨f2h, v2h⟩ := of_decodes d2h
  have r1h0 : (1 : ℝ) ≤ c1h := by exact_mod_cast hc1h0
  have r1h : (c1h : ℝ) ≤ 1443 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1h; push_cast at this; exact this
  have r1l := cast_abs_le' hc1l
  have r2h0 : (1 / 2 : ℝ) ≤ |(c2h : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).2 hc2h0; push_cast at this; exact this
  have r2h := cast_abs_le' hc2h
  have r2l := cast_abs_le' hc2l
  have r3 := cast_abs_le' hc3
  have r4 := cast_abs_le' hc4
  have r5 := cast_abs_le' hc5
  have r6 := cast_abs_le' hc6
  have r7 := cast_abs_le' hc7
  have r8 := cast_abs_le' hc8
  have r9 := cast_abs_le' hc9
  push_cast at r1l r2l r3 r4 r5 r6 r7 r8 r9 r2h
  have b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000 := by
    rw [v1h, abs_of_pos (by linarith only [r1h0])]; exact r1h
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have hη := η_le
  obtain ⟨fzr, fzl, fwh, vzl, vzr, vwh, hzl, hw, hwhb, hwh0, hwh60⟩ :=
    l64CoreW hP fz fr hz7 hz15 hr0 hnr hwb dzr dzl dwh
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  obtain ⟨fuu, ful, fp1h, fp1e, euu, hul, ep1, hp1, hp1b, hp1eb, hulb⟩ :=
    l64CoreP1 hP fwh f1h f2h (by rw [v1h]; exact r1h0) b1h (by rw [v2h]; exact r2h0) b2h hwhb hwh60
      duu dul dp1h dp1e
  have hCs : ∀ c ∈ [(c3 : ℝ), c4, c5, c6, c7, c8, c9], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h <;> rw [h]
    exacts [r3, r4, r5, r6, r7, r8, r9]
  -- `th + t1 = wh·p1h`
  obtain ⟨fth, ft1, vt1⟩ := hP fwh fp1h (hwp1.trans (by norm_num)) (hp1b.1.trans (by norm_num)) (by
      rw [abs_mul]
      exact (mul_le_mul hwp1 hp1b.1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by
      rcases hwh60 with h | h
      · left; rw [h, zero_mul]
      · right; exact ⟨h, le_trans (by norm_num) hp1b.2⟩)
  have vth := mul_val fth
  rw [dth] at fth ft1 vt1 vth
  rw [dt1] at ft1 vt1
  have eth := re_of vth
  have hwp : |val wh * val p1h| ≤ 1 / 255 * (1447 / 1000) := pm hwhb hp1b.1
  obtain ⟨eth', bth⟩ := fk_err eth hwp
  have hthb : |val th| ≤ 1 := by linarith only [bth]
  have hth60 : val th = 0 ∨ 1 / 2 ^ 60 ≤ |val th| := by
    rcases hwh0 with h | h
    · left; rw [vth, h, zero_mul, roundAt_of_onGrid onGrid_zero]
    · right
      have hp : 1 / 2 ^ 53 * (1 / 2) ≤ |val wh * val p1h| := by
        rw [abs_mul]; exact mul_le_mul h hp1b.2 (by norm_num) (abs_nonneg _)
      have h1 := abs_sub_abs_le_abs_sub (val wh * val p1h) (val th)
      rw [abs_sub_comm (val wh * val p1h)] at h1
      linarith only [hp, h1, eth']
  have ht1b : |val t1| ≤ 1 := by rw [vt1, abs_sub_comm]; linarith only [eth']
  -- `tl`
  obtain ⟨ftl, atl, htl0, q, g, m1, b, a1, a2, a3, a4, a5, a6, lo, g2, m2, m3, s3, eq, eg, em1, eb,
    ea1, ea2, ea3, ea4, ea5, ea6, elo, eg2, em2, em3, es3, etl⟩ :=
    hM fwh fzl fp1h fp1e ful ft1 hwhb hzl hp1b.1 hp1eb hulb ht1b
  rw [dtl] at ftl atl htl0 etl
  -- `h + e = s0 + th`
  obtain ⟨fh, fe, vhe⟩ := l64_f2s fs0 fth hsg hsb hthb (hth60.imp_right (le_trans (by norm_num)))
  have vh := add_val fh
  rw [dh] at fh fe vhe vh
  rw [de] at fe vhe
  have eh := re_of vh
  have hst : |val s0 + val th| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, hthb])
  obtain ⟨eh', -⟩ := fk_err eh hst
  have heb : |val e| ≤ 1 := by
    rw [show val e = -(val h - (val s0 + val th)) by linarith only [vhe], abs_neg]
    linarith only [eh']
  obtain ⟨ff, -, af⟩ := rn_add fe ftl heb atl (by norm_num)
  have vf := add_val ff
  rw [df] at ff af vf
  obtain ⟨fl, -, -⟩ := rn_add ff fll af (hll.trans (by norm_num : (1 : ℝ) / 2 ^ 43 ≤ 1))
    (by norm_num)
  have vl := add_val fl
  rw [dl] at fl vl
  have hA := l64Approx (cs := [c1h + c1l, c2h + c2l, c3, c4, c5, c6, c7, c8, c9]) rfl hI.poly
    (w := val wh + val zl) (by rw [hw]; exact hwb)
  simp only [List.map_cons, List.map_nil, Rat.cast_add] at hA
  rw [show 1 + (val wh + val zl) = val z * val r by rw [hw]; ring] at hA
  rw [v2h] at euu hul
  rw [v1h] at ep1 hp1
  obtain ⟨E1, E2, -⟩ := l64_err_real (k := val s0) (lh := 0) (lam := val ll)
    (by rw [hw]; exact hwb) hzl hwhb (by rw [abs_of_pos (by linarith only [r1h0])]; exact r1h) r1l r2h r2l
    hCs euu hul ep1 hp1 eq eg em1 eb ea1 ea2 ea3 ea4 ea5 ea6 elo eth vt1 eg2 em2 em3 es3 etl vhe eh (re_of vf) (re_of vl) (by ring) hA
  rw [hw] at E1 E2
  simp only [zero_add, sub_self, abs_zero] at E1
  refine ⟨fh, fl, val zl, val th, hzl, ?_, ?_, ?_⟩
  · -- `R = 1`: `z·R` is exact
    intro hr1
    rw [vzl, vzr, hr1, mul_one, roundAt_of_onGrid (onGrid_val fz), sub_self]
  · have hwhW : |val wh| ≤ |val z * val r - 1| + |val zl| := by
      rw [← hw]; have := abs_sub (val wh + val zl) (val zl)
      rwa [show val wh + val zl - val zl = val wh by ring] at this
    have hwp' : |val wh * val p1h| ≤ |val wh| * (1447 / 1000) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp1b.1 (abs_nonneg _)
    obtain ⟨-, b⟩ := fk_err eth hwp'
    have h0 := abs_nonneg (val wh)
    linarith only [hwhW, b, h0]
  refine ⟨by linarith only [E1], by linarith only [E2], ?_⟩
  · -- `z·R = 1`: every rounding is exact
    intro h1
    have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
    have vzr1 : val zr = 1 := by rw [vzr, h1]; exact roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num))
    have vzl0 : val zl = 0 := by rw [vzl, h1, vzr1, sub_self]
    have vwh0 : val wh = 0 := by rw [vwh, vzr1, sub_self]
    have vth0 : val th = 0 := by rw [vth, vwh0, zero_mul, g0]
    have vh0 : val h = val s0 := by rw [vh, vth0, add_zero, roundAt_of_onGrid (onGrid_val fs0)]
    have ve0 : val e = 0 := by linarith only [vhe, vh0, vth0]
    have vt10 : val t1 = 0 := by rw [vt1, vwh0, vth0, zero_mul, sub_zero]
    have vtl0 : val tl = 0 := htl0 vwh0 vzl0 vt10
    have vf0 : val f = 0 := by rw [vf, ve0, vtl0, add_zero, g0]
    exact ⟨vh0, by rw [vl, vf0, zero_add, roundAt_of_onGrid (onGrid_val fll)]⟩

/-- **The body of the kernel**, on real numbers. -/
private theorem l64BodyM_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P)
    {mid : L64Words → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64}
    (hM : L64MidOK mid W c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {z r s0 ll : Binary64} (fz : Fin64 z) (fr : Fin64 r) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hz7 : 7 / 10 ≤ val z) (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r) (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256)
    (hsg : ∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) (hsb : |val s0| ≤ 1100)
    (hll : |val ll| ≤ 1 / 2 ^ 43) :
    Fin64 (l64BodyM P mid W z r s0 ll).1 ∧ Fin64 (l64BodyM P mid W z r s0 ll).2 ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |val (l64BodyM P mid W z r s0 ll).1 + val (l64BodyM P mid W z r s0 ll).2 -
            (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          25 * |val z * val r - 1| / 2 ^ 69 + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 104 +
            |val ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
        |val (l64BodyM P mid W z r s0 ll).2| ≤ |val s0 + th| / 2 ^ 52 + |val z * val r - 1| / 2 ^ 14 +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z * val r = 1 →
          val (l64BodyM P mid W z r s0 ll).1 = val s0 ∧ val (l64BodyM P mid W z r s0 ll).2 = val ll) := by
  exact l64CoreM hI hP hM fz fr fs0 fll hz7 hz15 hr0 hnr hwb hsg hsb hll rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl

/-- **A body keeps `L64BodyOK`**, for any exact product error `P` and any middle that keeps
`L64MidOK`. -/
theorem l64BodyM_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P)
    {mid : L64Words → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64}
    (hM : L64MidOK mid W c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) :
    L64BodyOK (l64BodyM P mid W) (25 / 2 ^ 69) (1 / 2 ^ 14) := by
  intro z r s0 ll fz fr fs0 fll hz7 hz15 hr0 hnr hwb hsg hsb hll
  obtain ⟨g1, g2, zl, th, a, b, c, E1, E2, d⟩ :=
    l64BodyM_spec hI hP hM fz fr fs0 fll hz7 hz15 hr0 hnr hwb hsg hsb hll
  refine ⟨g1, g2, zl, th, a, b, c, ?_, ?_, fun hz hr => d (by rw [hz, hr, mul_one])⟩
  · linarith only [E1]
  · linarith only [E2]

/-- The body without FMA in its middle, with any exact product error `P`, keeps `L64BodyOK`. -/
theorem l64BodyP_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {P : Binary64 → Binary64 → Binary64 → Binary64} (hP : L64TP P) :
    L64BodyOK (l64BodyP P W) (25 / 2 ^ 69) (1 / 2 ^ 14) := by
  unfold l64BodyP; exact l64BodyM_ok (mid := l64Mid0) hI hP (l64Mid0_ok hI)

/-- **The body with FMA keeps `L64BodyOK`.** -/
theorem l64Body_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) :
    L64BodyOK (l64Body W) (25 / 2 ^ 69) (1 / 2 ^ 14) := by
  unfold l64Body
  exact l64BodyM_ok (P := fun a b p => ExecFloat.Binary.fma a b (-p)) (mid := l64MidF) hI l64_fmaTP
    (l64MidF_ok hI)

end Mathri.Log2
