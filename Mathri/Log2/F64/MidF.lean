/-
The middle of log2's body with FMA (`Mathri.Log2.l64MidF`):

    q  = fma(wh, fma(w4, fma(wh, C9, C8), fma(w2, fma(wh, C7, C6), fma(wh, C5, C4))), C3)
    lo = fma(wh·(wh + 2zl), q, ((p1e + ul) + C1l) + fma(C2l, wh, C2h·zl))
    tl = t1 + fma(wh + zl, lo, zl·p1h)

Each FMA rounds once the sum that `l64Mid0` rounds after rounding its product; the product, exact
here, is a step with no error (`re_self`), so the middle keeps `L64MidOK` (`l64MidF_ok`). `q` as
`C3 + wh·S` keeps one rounding of size `|C3|`: within `2^-53` of Horner's value (`l64_hornerF`).
-/
module

public import Mathri.Log2.F64.Kernel
import Mathri.F64.Err
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Steps -/

/-- An exact step is one rounding. -/
private theorem re_self (x : ℝ) : RE x x := by
  show |x - x| ≤ _
  rw [sub_self, abs_zero]; positivity

/-- One FMA step `x = RN(a·b + c)` against `A·B + C`, through bounds of the inputs' errors. -/
private theorem qf_step {x a b c A B C Ma MB M ea eb ec : ℝ}
    (hx : |x - (a * b + c)| ≤ 1 / 9007199254740992 * |a * b + c| + 1 / 2 ^ 200)
    (ha : |a - A| ≤ ea) (hb : |b - B| ≤ eb) (hc : |c - C| ≤ ec)
    (hMa : |a| ≤ Ma) (hMB : |B| ≤ MB) (hM : |a * b + c| ≤ M) :
    |x - (A * B + C)| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 + (Ma * eb + MB * ea) + ec := by
  have h1 : |x - (a * b + c)| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [this, hx]
  have h2 : |a * b - A * B| ≤ Ma * eb + MB * ea := by
    rw [show a * b - A * B = a * (b - B) + B * (a - A) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul hMa hb (abs_nonneg _) ((abs_nonneg _).trans hMa)
    · exact mul_le_mul hMB ha (abs_nonneg _) ((abs_nonneg _).trans hMB)
  rw [show x - (A * B + C) = (x - (a * b + c)) + (a * b - A * B) + (c - C) by ring]
  have h3 := abs_add_le ((x - (a * b + c)) + (a * b - A * B)) (c - C)
  have h4 := abs_add_le (x - (a * b + c)) (a * b - A * B)
  linarith only [h1, h2, h3, h4, hc]

/-- The polynomial of `q` against Horner's scheme, on real numbers. -/
private theorem hornR_q {w c3 c4 c5 c6 c7 c8 c9 : ℝ} :
    hornR [c3, c4, c5, c6, c7, c8, c9] w =
      w * (w ^ 4 * (w * c9 + c8) + (w ^ 2 * (w * c7 + c6) + (w * c5 + c4))) + c3 := by
  simp only [hornR]; ring

set_option maxRecDepth 8000 in
/-- **`q` by FMA**, within `2^-53` of `hornR` at `wh`. -/
private theorem l64_hornerF {w c3 c4 c5 c6 c7 c8 c9 : Binary64} (fw : Fin64 w)
    (hw : |val w| ≤ 1 / 255)
    (f3 : Fin64 c3) (f4 : Fin64 c4) (f5 : Fin64 c5) (f6 : Fin64 c6) (f7 : Fin64 c7)
    (f8 : Fin64 c8) (f9 : Fin64 c9) (b3 : |val c3| ≤ 1 / 2) (b4 : |val c4| ≤ 1 / 2)
    (b5 : |val c5| ≤ 1 / 2) (b6 : |val c6| ≤ 1 / 2) (b7 : |val c7| ≤ 1 / 2) (b8 : |val c8| ≤ 1 / 2)
    (b9 : |val c9| ≤ 1 / 2) :
    let w2 := w * w
    let w4 := w2 * w2
    let q := ExecFloat.Binary.fma w
      (ExecFloat.Binary.fma w4 (ExecFloat.Binary.fma w c9 c8)
        (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w c7 c6) (ExecFloat.Binary.fma w c5 c4))) c3
    Fin64 q ∧
      |val q - hornR [val c3, val c4, val c5, val c6, val c7, val c8, val c9] (val w)| ≤ 1 / 2 ^ 53 := by
  intro w2 w4 q
  have h1u : (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 := by norm_num
  -- w2 = w * w
  obtain ⟨fw2, ew2, aw2⟩ := rn_mul fw fw hw hw (by norm_num)
  have ew2' : |val w2 - val w ^ 2| ≤ 1 / 2 ^ 68 := by
    have := weaken_η ew2; have h1 := pm hw hw; rw [sq]
    linarith only [this, h1, h1u]
  have hw2ex : |val w ^ 2| ≤ 1 / 65025 := by rw [sq]; have := pm hw hw; linarith only [this]
  have hw2a : |val w2| ≤ 1 / 64000 := by have := abs_le_of_sub ew2'; linarith only [this, hw2ex]
  -- w4 = w2 * w2
  obtain ⟨fw4, ew4, -⟩ := rn_mul fw2 fw2 hw2a hw2a (by norm_num)
  have ew4' : |val w4 - val w ^ 4| ≤ 1 / 2 ^ 81 := by
    have h1 := weaken_η ew4
    have h2 := pm hw2a hw2a
    have h3 : |val w2 * val w2 - val w ^ 4| ≤ 1 / 2 ^ 82 := by
      have eq1 : val w2 * val w2 - val w ^ 4 = (val w2 - val w ^ 2) * (val w2 + val w ^ 2) := by ring
      rw [eq1]
      have hs := abs_add_le (val w2) (val w ^ 2)
      have hp := pm ew2' (show |val w2 + val w ^ 2| ≤ 1 / 32000 by linarith only [hs, hw2a, hw2ex])
      linarith only [hp]
    have eq2 : val w4 - val w ^ 4 = (val w4 - val w2 * val w2) + (val w2 * val w2 - val w ^ 4) := by ring
    rw [eq2]; refine (abs_add_le _ _).trans ?_; linarith only [h1, h2, h3, h1u]
  have hw4ex : |val w ^ 4| ≤ 1 / 4000000000 := by
    have := pm hw2ex hw2ex; rw [show val w ^ 2 * val w ^ 2 = val w ^ 4 by ring] at this
    linarith only [this]
  have hw4a : |val w4| ≤ 1 / 3900000000 := by have := abs_le_of_sub ew4'; linarith only [this, hw4ex]
  have hw0 := abs_nonneg (val w)
  have z0 : |(0 : ℝ)| ≤ 0 := by rw [abs_zero]
  -- the three pairs `w·c_{k+1} + c_k`
  have pair : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a| ≤ 1 / 2 → |val b| ≤ 1 / 2 →
      Fin64 (ExecFloat.Binary.fma w b a) ∧
        |val (ExecFloat.Binary.fma w b a) - (val w * val b + val a)| ≤ 1 / 2 ^ 53 ∧
        |val (ExecFloat.Binary.fma w b a)| ≤ 51 / 100 ∧ |val w * val b + val a| ≤ 51 / 100 := by
    intro a b fa fb ha hb
    obtain ⟨f, e, -⟩ := rn_fma fw fb fa hw hb ha (by norm_num)
    have hM : |val w * val b + val a| ≤ 1 / 255 * (1 / 2) + 1 / 2 := fk_abs_add (pm hw hb) ha
    obtain ⟨e', b'⟩ := fk_err (weaken_η e) hM
    exact ⟨f, by linarith only [e'], by linarith only [b'], by linarith only [hM]⟩
  obtain ⟨f45, e45, a45, x45⟩ := pair f4 f5 b4 b5
  obtain ⟨f67, e67, a67, x67⟩ := pair f6 f7 b6 b7
  obtain ⟨f89, e89, a89, x89⟩ := pair f8 f9 b8 b9
  -- `B = w2·t67 + t45`
  obtain ⟨fB, eB, -⟩ := rn_fma fw2 f67 f45 hw2a a67 a45 (by norm_num)
  have hMB : |val w2 * val (ExecFloat.Binary.fma w c7 c6) + val (ExecFloat.Binary.fma w c5 c4)| ≤
      1 / 64000 * (51 / 100) + 51 / 100 := fk_abs_add (pm hw2a a67) a45
  have eB' := qf_step (weaken_η eB) ew2' e67 e45 hw2a x67 hMB
  have xB : |val w ^ 2 * (val w * val c7 + val c6) + (val w * val c5 + val c4)| ≤ 52 / 100 := by
    have := fk_abs_add (pm hw2ex x67) x45; linarith only [this]
  have eB2 : |val (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w c7 c6) (ExecFloat.Binary.fma w c5 c4)) -
      (val w ^ 2 * (val w * val c7 + val c6) + (val w * val c5 + val c4))| ≤ 1 / 2 ^ 52 := by
    refine eB'.trans ?_; norm_num
  have aB : |val (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w c7 c6) (ExecFloat.Binary.fma w c5 c4))| ≤
      53 / 100 := by
    have := abs_le_of_sub eB2; linarith only [this, xB]
  -- `S = w4·t89 + B`
  obtain ⟨fS, eS, -⟩ := rn_fma fw4 f89 fB hw4a a89 aB (by norm_num)
  have hMS : |val w4 * val (ExecFloat.Binary.fma w c9 c8) +
      val (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w c7 c6) (ExecFloat.Binary.fma w c5 c4))| ≤
      1 / 3900000000 * (51 / 100) + 53 / 100 := fk_abs_add (pm hw4a a89) aB
  have eS' := qf_step (weaken_η eS) ew4' e89 eB2 hw4a x89 hMS
  have xS : |val w ^ 4 * (val w * val c9 + val c8) +
      (val w ^ 2 * (val w * val c7 + val c6) + (val w * val c5 + val c4))| ≤ 53 / 100 := by
    have := fk_abs_add (pm hw4ex x89) xB; linarith only [this]
  have eS2 : |val (ExecFloat.Binary.fma w4 (ExecFloat.Binary.fma w c9 c8)
      (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w c7 c6) (ExecFloat.Binary.fma w c5 c4))) -
      (val w ^ 4 * (val w * val c9 + val c8) +
        (val w ^ 2 * (val w * val c7 + val c6) + (val w * val c5 + val c4)))| ≤ 1 / 2 ^ 51 := by
    refine eS'.trans ?_; norm_num
  have aS : |val (ExecFloat.Binary.fma w4 (ExecFloat.Binary.fma w c9 c8)
      (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w c7 c6) (ExecFloat.Binary.fma w c5 c4)))| ≤
      54 / 100 := by
    have := abs_le_of_sub eS2; linarith only [this, xS]
  -- `q = w·S + c3`
  obtain ⟨fq, eq_, -⟩ := rn_fma fw fS f3 hw aS b3 (by norm_num)
  have hMq : |val w * val (ExecFloat.Binary.fma w4 (ExecFloat.Binary.fma w c9 c8)
      (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w c7 c6) (ExecFloat.Binary.fma w c5 c4))) +
      val c3| ≤ 1 / 255 * (54 / 100) + 1 / 2 := fk_abs_add (pm hw aS) b3
  have eq' := qf_step (weaken_η eq_) (show |val w - val w| ≤ 0 by rw [sub_self, abs_zero]) eS2
    (show |val c3 - val c3| ≤ 0 by rw [sub_self, abs_zero]) hw xS hMq
  refine ⟨fq, ?_⟩
  rw [hornR_q]
  refine eq'.trans ?_; norm_num

set_option maxRecDepth 8000 in
/-- The low part `lo` of `P1` with FMA, on named steps. -/
private theorem l64LoF {wh zl q p1e ul c1l c2l c2h zz g m1 a1 a2 a4 a5 a6 lo : Binary64}
    (fwh : Fin64 wh) (fzl : Fin64 zl) (fq : Fin64 q) (fp1e : Fin64 p1e) (ful : Fin64 ul)
    (f1l : Fin64 c1l) (f2l : Fin64 c2l) (f2h : Fin64 c2h) (hwp1 : |val wh| ≤ 1)
    (hzl : |val zl| ≤ 1 / 2 ^ 52) (hqb : |val q| ≤ 1) (hp1eb : |val p1e| ≤ 1) (hulb : |val ul| ≤ 1)
    (b1l : |val c1l| ≤ 1 / 2 ^ 54) (b2l : |val c2l| ≤ 1 / 2 ^ 54) (b2h : |val c2h| ≤ 3 / 4)
    (dzz : zl + zl = zz) (dg : wh + zz = g) (dm1 : wh * g = m1)
    (da1 : p1e + ul = a1) (da2 : a1 + c1l = a2) (da4 : c2h * zl = a4)
    (da5 : ExecFloat.Binary.fma c2l wh a4 = a5) (da6 : a2 + a5 = a6)
    (dlo : ExecFloat.Binary.fma m1 q a6 = lo) :
    Fin64 lo ∧ |val lo| ≤ 2 ^ 20 ∧ RE (val g) (val wh + (val zl + val zl)) ∧
      RE (val m1) (val wh * val g) ∧ RE (val a1) (val p1e + val ul) ∧
      RE (val a2) (val a1 + val c1l) ∧ RE (val a4) (val c2h * val zl) ∧
      RE (val a5) (val c2l * val wh + val a4) ∧
      RE (val a6) (val a2 + val a5) ∧ RE (val lo) (val a6 + val m1 * val q) := by
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  have fzz : Fin64 (zl + zl) := add_fin fzl fzl
    ((abs_add_le _ _).trans (by linarith [show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have vzz : val (zl + zl) = val zl + val zl := by
    refine add_exact fzz ?_
    obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fzl
    refine ⟨m, e + 1, ?_, hm1, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; ring
  rw [dzz] at fzz vzz
  have hzzb : |val zz| ≤ 1 := by
    rw [vzz]; have := abs_add_le (val zl) (val zl); linarith only [this, hzl]
  obtain ⟨fg, -, ag⟩ := rn_add fwh fzz hwp1 hzzb (by norm_num)
  have eg := re_of (add_val fg)
  rw [vzz] at eg
  rw [dg] at fg ag eg
  obtain ⟨fm1, -, am1⟩ := rn_mul fwh fg hwp1 ag (by norm_num)
  have em1 := re_of (mul_val fm1)
  rw [dm1] at fm1 am1 em1
  obtain ⟨fa1, -, aa1⟩ := rn_add fp1e ful hp1eb hulb (by norm_num)
  have ea1 := re_of (add_val fa1)
  rw [da1] at fa1 aa1 ea1
  obtain ⟨fa2, -, aa2⟩ := rn_add fa1 f1l aa1 (b1l.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1))
    (by norm_num)
  have ea2 := re_of (add_val fa2)
  rw [da2] at fa2 aa2 ea2
  obtain ⟨fa4, -, aa4⟩ := rn_mul f2h fzl (b2h.trans (by norm_num : (3 : ℝ) / 4 ≤ 1))
    hzl1 (by norm_num)
  have ea4 := re_of (mul_val fa4)
  rw [da4] at fa4 aa4 ea4
  obtain ⟨fa5, -, aa5⟩ := rn_fma f2l fwh fa4 (b2l.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1))
    hwp1 aa4 (by norm_num)
  have ea5 := re_of (fma_val fa5)
  rw [da5] at fa5 aa5 ea5
  obtain ⟨fa6, -, aa6⟩ := rn_add fa2 fa5 aa2 aa5 (by norm_num)
  have ea6 := re_of (add_val fa6)
  rw [da6] at fa6 aa6 ea6
  obtain ⟨flo, -, alo⟩ := rn_fma fm1 fq fa6 am1 hqb aa6 (by norm_num)
  have elo := re_of (fma_val flo)
  rw [dlo, add_comm (val m1 * val q) (val a6)] at elo
  rw [dlo] at flo alo
  exact ⟨flo, alo.trans (by norm_num), eg, em1, ea1, ea2, ea4, ea5, ea6, elo⟩

set_option maxRecDepth 8000 in
/-- The low part `tl` of `w·P1` with FMA, on named steps. -/
private theorem l64TlF {wh zl lo p1h t1 g2 m3 s3 tl : Binary64} (fwh : Fin64 wh) (fzl : Fin64 zl)
    (flo : Fin64 lo) (fp1h : Fin64 p1h) (ft1 : Fin64 t1) (hwp1 : |val wh| ≤ 1)
    (hzl : |val zl| ≤ 1 / 2 ^ 52) (alo : |val lo| ≤ 2 ^ 20) (hp1b : |val p1h| ≤ 1447 / 1000)
    (ht1b : |val t1| ≤ 1) (dg2 : wh + zl = g2) (dm3 : zl * p1h = m3)
    (ds3 : ExecFloat.Binary.fma g2 lo m3 = s3) (dtl : t1 + s3 = tl) :
    Fin64 tl ∧ |val tl| ≤ 2 ^ 30 ∧ val g2 = Model.roundAt fmt (val wh + val zl) ∧
      val m3 = Model.roundAt fmt (val zl * val p1h) ∧
      val s3 = Model.roundAt fmt (val g2 * val lo + val m3) ∧
      val tl = Model.roundAt fmt (val t1 + val s3) := by
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  obtain ⟨fg2, -, ag2⟩ := rn_add fwh fzl hwp1 hzl1 (by norm_num)
  have vg2 := add_val fg2
  rw [dg2] at fg2 ag2 vg2
  obtain ⟨fm3, -, am3⟩ := rn_mul fzl fp1h hzl1 (hp1b.trans (by norm_num : (1447 : ℝ) / 1000 ≤ 3 / 2))
    (by norm_num)
  have vm3 := mul_val fm3
  rw [dm3] at fm3 am3 vm3
  obtain ⟨fs3, -, as3⟩ := rn_fma fg2 flo fm3 ag2 alo am3 (by norm_num)
  have vs3 := fma_val fs3
  rw [ds3] at fs3 as3 vs3
  obtain ⟨ftl, -, atl⟩ := rn_add ft1 fs3 ht1b as3 (by norm_num)
  have vtl := add_val ftl
  rw [dtl] at ftl atl vtl
  exact ⟨ftl, atl.trans (by norm_num), vg2, vm3, vs3, vtl⟩

/-! ## The middle -/

set_option maxRecDepth 8000 in
/-- **The middle with FMA keeps `L64MidOK`.** -/
theorem l64MidF_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) :
    L64MidOK l64MidF W c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 := by
  intro wh zl p1h p1e ul t1 fwh fzl fp1h fp1e ful ft1 hwhb hzl hp1b hp1eb hulb ht1b
  obtain ⟨hc1h0, hc1h, hc1l, hc2h0, hc2h, hc2l, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, d1l⟩, d2h⟩, d2l⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩ := hdec
  obtain ⟨f1l, v1l⟩ := of_decodes d1l
  obtain ⟨f2h, v2h⟩ := of_decodes d2h
  obtain ⟨f2l, v2l⟩ := of_decodes d2l
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨f7, v7⟩ := of_decodes d7
  obtain ⟨f8, v8⟩ := of_decodes d8
  obtain ⟨f9, v9⟩ := of_decodes d9
  have r1l := cast_abs_le' hc1l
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
  have b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54 := by rw [v1l]; exact r1l
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have b2l : |val (d64 W.wC2l)| ≤ 1 / 2 ^ 54 := by rw [v2l]; exact r2l
  have hCs : ∀ c ∈ [(c3 : ℝ), c4, c5, c6, c7, c8, c9], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h <;> rw [h]
    exacts [r3, r4, r5, r6, r7, r8, r9]
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  obtain ⟨fq, eq⟩ := l64_hornerF fwh hwhb f3 f4 f5 f6 f7 f8 f9 (by rw [v3]; exact r3)
    (by rw [v4]; exact r4) (by rw [v5]; exact r5) (by rw [v6]; exact r6) (by rw [v7]; exact r7)
    (by rw [v8]; exact r8) (by rw [v9]; exact r9)
  change Fin64 (l64QF W wh) at fq
  change |val (l64QF W wh) - _| ≤ _ at eq
  rw [v3, v4, v5, v6, v7, v8, v9] at eq
  have hqb : |val (l64QF W wh)| ≤ 1 := by
    have h1 := hornR_le (hwhb.trans (by norm_num)) _ hCs
    have h2 := abs_le_of_sub eq; linarith only [h1, h2]
  obtain ⟨flo, alo, eg, em1, ea1, ea2, ea4, ea5, ea6, elo⟩ := l64LoF fwh fzl fq fp1e ful f1l
    f2l f2h hwp1 hzl hqb hp1eb hulb b1l b2l b2h rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨ftl, atl, vg2, vm3, vs3, vtl⟩ := l64TlF fwh fzl flo fp1h ft1 hwp1 hzl alo hp1b ht1b
    rfl rfl rfl rfl
  rw [v1l] at ea2
  rw [v2l] at ea5
  rw [v2h] at ea4
  refine ⟨ftl, atl, fun h0 z0 t0 => ?_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq, eg, em1,
    re_self _, ea1, ea2, re_self _, ea4, ea5, ea6, elo, re_of vg2, re_self _, re_of vm3, re_of vs3,
    re_of vtl⟩
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have vg20 : val (wh + zl) = 0 := by rw [vg2, h0, z0, add_zero, g0]
  refine vtl.trans ?_
  rw [t0, vs3, vm3, vg20, z0]
  simp only [zero_mul, add_zero, g0]

end Mathri.Log2
