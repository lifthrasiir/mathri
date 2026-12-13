/-
The body of the binary64 `log2_p0` kernel, after the reduction and the table reads of `l64Ker`
(`Mathri.Log2.l64KerB`):

    zr = z·R,  zl = fma(z, R, -zr),  wh = zr - 1          w = wh + zl = z·R - 1, exactly
    th = wh·C1h,  t1 = fma(wh, C1h, -th)                 th + t1 = wh·C1h, exactly
    w2 = wh·wh
    q  = fma(w2, fma(w2, fma(wh, C7, C6), fma(wh, C5, C4)), fma(wh, C3, C2))
    lo = fma(wh, C1l, zl·C1h) + (wh·(wh + (zl + zl)))·q
    h  = s0 + th,  e = (s0 - h) + th                     h + e = s0 + th, exactly
    l  = ((e + t1) + lo) + Ll

The coefficients are the first seven of `p0`'s (`L64Words`), without `C2l`; `q`'s operations
run beside the sum `h`. `l64pBody_ok`: `h + l` is within `2^-55·|w| + …` of
`s0 + Ll + log2(z·R)` (`Mathri.Log2.l64p_err`), so the kernel is within about `2^-55` of `log2 x`
(`Mathri.Log2.l64KerB_spec`), far below the `2^-54` that a faithful result needs.

`l64PolyOK7` is the obligation on the seven coefficients: with them `w·P(w)` is within
`3·2^-57·|w|` of `log2(1 + w)` (`l64Approx7`).
-/
module

import Mathri.Log2.F64.P0.Err
public import Mathri.Log2.F64.Kernel
public import Mathri.F64.Err
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- The obligation on the seven coefficients. -/
def l64PolyOK7 (cs : List ℚ) : Bool := decide (l64PolyD 0 cs ≤ 1 / 2 ^ 61)

/-- **The polynomial against `log2 (1 + w)`**, for 7 coefficients under `l64PolyOK7`. -/
theorem l64Approx7 {cs : List ℚ} (hl : cs.length = 7) (h : l64PolyOK7 cs = true) {w : ℝ}
    (hw : |w| ≤ 1 / 256) :
    |w * hornR (cs.map (fun c : ℚ => (c : ℝ))) w - Real.logb 2 (1 + w)| ≤ 3 / 2 ^ 57 * |w| := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL1 : 6931 / 10000 ≤ L := Mathri.Real.log2_gt.le
  have hD := l64PolyD_spec ⟨h1, h2⟩ hw 0 cs
  rw [hl] at hD
  have hD' : (l64PolyD 0 cs : ℝ) ≤ 1 / 2 ^ 61 := by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  have hS := hornR_logCoefs L w 7 0
  simp only [zero_add, pow_one] at hS
  have hT := Mathri.Real.log_one_add_taylor (w := w) (hw.trans_lt (by norm_num)) 7
  set S := ∑ i ∈ Finset.range 7, (-1 : ℝ) ^ i * w ^ (i + 1) / (i + 1) with hSd
  have hSL : w * hornR (logCoefs L 0 7) w = S / L := by
    rw [hS, hSd, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.cast_zero, zero_add]
    field_simp
  have hw0 := abs_nonneg w
  -- the Taylor remainder, relative to `|w|`
  have hR : |w| ^ 8 / (1 - |w|) / L ≤ 47 / 2 ^ 61 * |w| := by
    have h7 : |w| ^ 7 ≤ (1 / 256) ^ 7 := pow_le_pow_left₀ hw0 hw 7
    have hd : (255 / 256 : ℝ) ≤ 1 - |w| := by linarith
    rw [div_div, div_le_iff₀ (by positivity)]
    have e : |w| ^ 8 = |w| * |w| ^ 7 := by ring
    rw [e]
    have h3 : |w| * |w| ^ 7 ≤ |w| * (1 / 256) ^ 7 := mul_le_mul_of_nonneg_left h7 hw0
    have h4 : (255 / 256 : ℝ) * (6931 / 10000) ≤ (1 - |w|) * L :=
      mul_le_mul hd hL1 (by norm_num) (by linarith)
    have h5 : |w| * ((255 / 256 : ℝ) * (6931 / 10000)) ≤ |w| * ((1 - |w|) * L) :=
      mul_le_mul_of_nonneg_left h4 hw0
    nlinarith only [h3, h5, hw0]
  have hT' : |(S - Real.log (1 + w)) / L| ≤ 47 / 2 ^ 61 * |w| := by
    rw [abs_div, abs_of_pos hL0, abs_sub_comm]
    exact (div_le_div_of_nonneg_right hT hL0.le).trans hR
  have e : w * hornR (cs.map (fun c : ℚ => (c : ℝ))) w - Real.logb 2 (1 + w) =
      w * (hornR (cs.map (fun c : ℚ => (c : ℝ))) w - hornR (logCoefs L 0 7) w) +
        (S - Real.log (1 + w)) / L := by
    rw [Mathri.Real.logb2_eq, mul_sub, hSL]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hm : |w| * |hornR (cs.map (fun c : ℚ => (c : ℝ))) w - hornR (logCoefs L 0 7) w| ≤
      |w| * (1 / 2 ^ 61) := mul_le_mul_of_nonneg_left (hD.trans hD') hw0
  linarith only [hm, hT']

/-! ## The body -/

/-- The body: `(h, l)`. -/
def l64pBody (W : L64Words) (z r s0 ll : Binary64) : Binary64 × Binary64 :=
  let zr := z * r
  let zl := ExecFloat.Binary.fma z r (-zr)
  let wh := zr - d64 wOne64
  let th := wh * d64 W.wC1h
  let t1 := ExecFloat.Binary.fma wh (d64 W.wC1h) (-th)
  let w2 := wh * wh
  let q := ExecFloat.Binary.fma w2
    (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma wh (d64 W.wC7) (d64 W.wC6))
      (ExecFloat.Binary.fma wh (d64 W.wC5) (d64 W.wC4)))
    (ExecFloat.Binary.fma wh (d64 W.wC3) (d64 W.wC2h))
  let lo := ExecFloat.Binary.fma wh (d64 W.wC1l) (zl * d64 W.wC1h) + (wh * (wh + (zl + zl))) * q
  let h := s0 + th
  let e := (s0 - h) + th
  (h, ((e + t1) + lo) + ll)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- The body on named steps. -/
private theorem l64pCore {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {z r s0 ll zr zl wh th t1 w2 a1 a2 a3 bq q m f g g2 m1 b lo h e f1 f2 l : Binary64}
    (fz : Fin64 z) (fr : Fin64 r) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hz7 : 7 / 10 ≤ val z) (hr0 : 0 < val r) (hnr : ∃ n : ℤ, val r = n / 2 ^ 28)
    (hwb : |val z * val r - 1| ≤ 1 / 256)
    (hsg : ∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) (hsb : |val s0| ≤ 1100)
    (hll : |val ll| ≤ 1 / 2 ^ 43)
    (dzr : z * r = zr) (dzl : ExecFloat.Binary.fma z r (-zr) = zl) (dwh : zr - d64 wOne64 = wh)
    (dth : wh * d64 W.wC1h = th) (dt1 : ExecFloat.Binary.fma wh (d64 W.wC1h) (-th) = t1)
    (dw2 : wh * wh = w2) (da1 : ExecFloat.Binary.fma wh (d64 W.wC3) (d64 W.wC2h) = a1)
    (da2 : ExecFloat.Binary.fma wh (d64 W.wC5) (d64 W.wC4) = a2)
    (da3 : ExecFloat.Binary.fma wh (d64 W.wC7) (d64 W.wC6) = a3)
    (dbq : ExecFloat.Binary.fma w2 a3 a2 = bq) (dq : ExecFloat.Binary.fma w2 bq a1 = q)
    (dm : zl * d64 W.wC1h = m) (df : ExecFloat.Binary.fma wh (d64 W.wC1l) m = f)
    (dg : zl + zl = g) (dg2 : wh + g = g2) (dm1 : wh * g2 = m1) (db : m1 * q = b)
    (dlo : f + b = lo) (dh : s0 + th = h) (de : (s0 - h) + th = e) (df1 : e + t1 = f1)
    (df2 : f1 + lo = f2) (dl : f2 + ll = l) :
    Fin64 h ∧ Fin64 l ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |val h + val l - (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          1 / 2 ^ 55 * |val z * val r - 1| + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 104 +
            |val ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
        |val l| ≤ |val s0 + th| / 2 ^ 52 + 1 / 256 * |val z * val r - 1| +
          7 * |zl| + 2 * |val ll| + 1 / 2 ^ 180 ∧
        (val z * val r = 1 → val h = val s0 ∧ val l = val ll) := by
  obtain ⟨hc1h0, hc1h, hc1l, -, hc2h, -, hc3, hc4, hc5, hc6, hc7, -, -⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1h, d1l⟩, d2h⟩, -⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, -⟩, -⟩ := hdec
  obtain ⟨f1h, v1h⟩ := F64.of_decodes d1h
  obtain ⟨f1l, v1l⟩ := F64.of_decodes d1l
  obtain ⟨f2h, v2h⟩ := F64.of_decodes d2h
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨f4, v4⟩ := F64.of_decodes d4
  obtain ⟨f5, v5⟩ := F64.of_decodes d5
  obtain ⟨f6, v6⟩ := F64.of_decodes d6
  obtain ⟨f7, v7⟩ := F64.of_decodes d7
  have r1h0 : (1 : ℝ) ≤ c1h := by exact_mod_cast hc1h0
  have r1h : (c1h : ℝ) ≤ 1443 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1h; push_cast at this; exact this
  have r1l := cast_abs_le' hc1l
  have r2h := cast_abs_le' hc2h
  have r3 := cast_abs_le' hc3
  have r4 := cast_abs_le' hc4
  have r5 := cast_abs_le' hc5
  have r6 := cast_abs_le' hc6
  have r7 := cast_abs_le' hc7
  push_cast at r1l r2h r3 r4 r5 r6 r7
  have b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000 := by
    rw [v1h, abs_of_pos (by linarith)]; exact r1h
  have b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54 := by rw [v1l]; exact r1l
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have b3 : |val (d64 W.wC3)| ≤ 1 / 2 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 2 := by rw [v4]; exact r4
  have b5 : |val (d64 W.wC5)| ≤ 1 / 2 := by rw [v5]; exact r5
  have b6 : |val (d64 W.wC6)| ≤ 1 / 2 := by rw [v6]; exact r6
  have b7 : |val (d64 W.wC7)| ≤ 1 / 2 := by rw [v7]; exact r7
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
  obtain ⟨fzr, fzl, vzl⟩ := l64_twoProd fz fr (hzr2.trans (by norm_num))
    (Or.inr ⟨by rw [abs_of_pos (by linarith)]; linarith, hr28⟩)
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
  obtain ⟨fone, vone⟩ := F64.of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at vone
  have hzrb : |val zr - 1| ≤ 1 / 256 + 1 / 2 ^ 52 := by
    have e : val zr - 1 = (val z * val r - 1) - val zl := by rw [vzl]; ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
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
  -- `th + t1 = wh·C1h`
  obtain ⟨fth, ft1, vt1⟩ := l64_twoProd fwh f1h (by
      rw [abs_mul]
      exact (mul_le_mul hwp1 b1h (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by
      rcases hwh60 with h | h
      · left; rw [h, zero_mul]
      · right; refine ⟨h, ?_⟩; rw [v1h, abs_of_pos (by linarith)]; linarith)
  have vth := mul_val fth
  rw [dth] at fth ft1 vt1 vth
  rw [dt1] at ft1 vt1
  have eth := re_of vth
  have hthb : |val th| ≤ 1 := by
    obtain ⟨-, b⟩ := fk_err eth (pm hwhb b1h); linarith only [b]
  have hth60 : val th = 0 ∨ 1 / 2 ^ 60 ≤ |val th| := by
    rcases hwh0 with h | h
    · left; rw [vth, h, zero_mul, roundAt_of_onGrid onGrid_zero]
    · right
      have hp : 1 / 2 ^ 53 * 1 ≤ |val wh * val (d64 W.wC1h)| := by
        rw [abs_mul, v1h, abs_of_pos (show (0 : ℝ) < c1h by linarith)]
        exact mul_le_mul h r1h0 (by norm_num) (abs_nonneg _)
      have h1 := abs_sub_abs_le_abs_sub (val wh * val (d64 W.wC1h)) (val th)
      rw [abs_sub_comm (val wh * val (d64 W.wC1h))] at h1
      linarith only [hp, h1, eth]
  -- Estrin's scheme
  obtain ⟨fw2, ew2, aw2⟩ := rn_mul fwh fwh hwp1 hwp1 (by norm_num)
  rw [dw2] at fw2 ew2 aw2
  obtain ⟨fa1, ea1, aa1⟩ := rn_fma fwh f3 f2h hwp1 b3 b2h (by norm_num)
  rw [da1] at fa1 ea1 aa1
  obtain ⟨fa2, ea2, aa2⟩ := rn_fma fwh f5 f4 hwp1 b5 b4 (by norm_num)
  rw [da2] at fa2 ea2 aa2
  obtain ⟨fa3, ea3, aa3⟩ := rn_fma fwh f7 f6 hwp1 b7 b6 (by norm_num)
  rw [da3] at fa3 ea3 aa3
  obtain ⟨fbq, ebq, abq⟩ := rn_fma fw2 fa3 fa2 aw2 aa3 aa2 (by norm_num)
  rw [dbq] at fbq ebq abq
  obtain ⟨fq, eq, -⟩ := rn_fma fw2 fbq fa1 aw2 abq aa1 (by norm_num)
  rw [dq] at fq eq
  obtain ⟨hqe, hqb⟩ := l64p_q hwhb b2h b3 b4 b5 b6 b7 (weaken_η ea1) (weaken_η ea2)
    (weaken_η ea3) (weaken_η ew2) (weaken_η ebq) (weaken_η eq)
  -- `lo`
  obtain ⟨fm, em, am⟩ := rn_mul fzl f1h hzl1 b1h (by norm_num)
  have vm := mul_val fm
  rw [dm] at fm em am vm
  obtain ⟨ff, ef, af⟩ := rn_fma fwh f1l fm hwp1 b1l am (by norm_num)
  have vf := fma_val ff
  rw [df] at ff ef af vf
  have fg : Fin64 (zl + zl) := add_fin fzl fzl
    ((abs_add_le _ _).trans (by linarith [show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have vg : val (zl + zl) = val zl + val zl := by
    refine add_exact fg ?_
    obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fzl
    refine ⟨m, e + 1, ?_, hm1, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; ring
  rw [dg] at fg vg
  have hgb : |val g| ≤ 1 := by
    rw [vg]; have := abs_add_le (val zl) (val zl); linarith only [this, hzl]
  obtain ⟨fg2, eg2, ag2⟩ := rn_add fwh fg hwp1 hgb (by norm_num)
  have vg2 := add_val fg2
  rw [dg2] at fg2 eg2 ag2 vg2
  rw [vg] at eg2 vg2
  obtain ⟨fm1, em1, am1⟩ := rn_mul fwh fg2 hwp1 ag2 (by norm_num)
  have vm1 := mul_val fm1
  rw [dm1] at fm1 em1 am1 vm1
  obtain ⟨fb, eb, ab⟩ := rn_mul fm1 fq am1 hqb (by norm_num)
  have vb := mul_val fb
  rw [db] at fb eb ab vb
  obtain ⟨flo, elo, alo⟩ := rn_add ff fb af ab (by norm_num)
  have vlo := add_val flo
  rw [dlo] at flo elo alo vlo
  obtain ⟨hloe, hlob⟩ := l64p_lo hwhb hqb b1h b1l (weaken_η em) (weaken_η ef) (weaken_η eg2)
    (weaken_η em1) (weaken_η eb) (weaken_η elo)
  -- `h + e = s0 + th`
  obtain ⟨fh, fe, vhe⟩ := l64_f2s fs0 fth hsg hsb hthb (hth60.imp_right (le_trans (by norm_num)))
  have vh := add_val fh
  rw [dh] at fh fe vhe vh
  rw [de] at fe vhe
  have eh := re_of vh
  have heb : |val e| ≤ 1 := by
    obtain ⟨e', -⟩ := fk_err eh ((abs_add_le _ _).trans (add_le_add hsb hthb))
    rw [show val e = -(val h - (val s0 + val th)) by linarith only [vhe], abs_neg]
    linarith only [e']
  have ht1b : |val t1| ≤ 1 := by
    rw [vt1, abs_sub_comm]; obtain ⟨e', -⟩ := fk_err eth (pm hwp1 b1h); linarith only [e']
  -- `l`
  obtain ⟨ff1, ef1, af1⟩ := rn_add fe ft1 heb ht1b (by norm_num)
  have vf1 := add_val ff1
  rw [df1] at ff1 ef1 af1 vf1
  obtain ⟨ff2, ef2, af2⟩ := rn_add ff1 flo af1 alo (by norm_num)
  have vf2 := add_val ff2
  rw [df2] at ff2 ef2 af2 vf2
  obtain ⟨fl, el, -⟩ := rn_add ff2 fll af2 (hll.trans (by norm_num : (1 : ℝ) / 2 ^ 43 ≤ 1))
    (by norm_num)
  have vl := add_val fl
  rw [dl] at fl el vl
  refine ⟨fh, fl, val zl, val th, hzl, ?_, ?_⟩
  · -- `R = 1`: `z·R` is exact
    intro hr1
    rw [vzl, vzr, hr1, mul_one, roundAt_of_onGrid (onGrid_val fz), sub_self]
  -- the polynomial against `log2`
  have hwr : |val wh + val zl| ≤ 1 / 256 := by rw [hw]; exact hwb
  have hA := l64Approx7 (cs := [c1h + c1l, c2h, c3, c4, c5, c6, c7]) rfl hP hwr
  simp only [List.map_cons, List.map_nil, hornR, Rat.cast_add, mul_zero, add_zero] at hA
  rw [← v1h, ← v1l, ← v2h, ← v3, ← v4, ← v5, ← v6, ← v7] at hA
  have hC : ∀ c ∈ [val (d64 W.wC3), val (d64 W.wC4), val (d64 W.wC5), val (d64 W.wC6),
      val (d64 W.wC7)], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> rw [h]
    exacts [b3, b4, b5, b6, b7]
  have hR2 := hornR_le (hwr.trans (by norm_num)) _ hC
  have hRR := hornR_lip (hwhb.trans (by norm_num)) (hwr.trans (by norm_num)) _ hC
  simp only [hornR, mul_zero, add_zero] at hR2 hRR
  rw [show val wh - (val wh + val zl) = -val zl by ring, abs_neg] at hRR
  obtain ⟨E1, E2, E3⟩ := l64p_err hwhb hzl hwr b1h b1l b2h hR2 hRR hqe hloe hlob
    (by rw [vt1]; ring) eth vhe eh (weaken_η ef1) (weaken_η ef2) (weaken_η el) hA le_rfl
  rw [hw, show 1 + (val z * val r - 1) = val z * val r by ring] at E1
  rw [hw] at E2 E3
  refine ⟨E3, E1, E2, ?_⟩
  -- `z·R = 1`: every rounding is exact
  intro h1
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have vzr1 : val zr = 1 := by rw [vzr, h1]; exact roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num))
  have vzl0 : val zl = 0 := by rw [vzl, h1, vzr1, sub_self]
  have vwh0 : val wh = 0 := by rw [vwh, vzr1, sub_self]
  have vth0 : val th = 0 := by rw [vth, vwh0, zero_mul, g0]
  have vh0 : val h = val s0 := by rw [vh, vth0, add_zero, roundAt_of_onGrid (onGrid_val fs0)]
  have ve0 : val e = 0 := by linarith only [vhe, vh0, vth0]
  have vt10 : val t1 = 0 := by rw [vt1, vwh0, vth0, zero_mul, sub_zero]
  have vm0 : val m = 0 := by rw [vm, vzl0, zero_mul, g0]
  have vf0 : val f = 0 := by rw [vf, vwh0, vm0, zero_mul, add_zero, g0]
  have vg20 : val g2 = 0 := by rw [vg2, vwh0, vzl0, add_zero, add_zero, g0]
  have vm10 : val m1 = 0 := by rw [vm1, vwh0, zero_mul, g0]
  have vb0 : val b = 0 := by rw [vb, vm10, zero_mul, g0]
  have vlo0 : val lo = 0 := by rw [vlo, vf0, vb0, add_zero, g0]
  have vf10 : val f1 = 0 := by rw [vf1, ve0, vt10, add_zero, g0]
  have vf20 : val f2 = 0 := by rw [vf2, vf10, vlo0, add_zero, g0]
  exact ⟨vh0, by rw [vl, vf20, zero_add, roundAt_of_onGrid (onGrid_val fll)]⟩

/-- **The body** meets the kernel's obligation, with `c = 2^-55` and `L = 1/256`. -/
theorem l64pBody_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    L64BodyOK (l64pBody W) (1 / 2 ^ 55) (1 / 256) := by
  intro z r s0 ll fz fr fs0 fll hz7 _ hr0 hnr hwb hsg hsb hll
  obtain ⟨g1, g2, zl, th, a, b, c, E1, E2, d⟩ := l64pCore hI hP fz fr fs0 fll hz7 hr0 hnr hwb hsg
    hsb hll rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨g1, g2, zl, th, a, b, c, E1, E2, fun hz hr => d (by rw [hz, hr, mul_one])⟩

end Mathri.Log2
