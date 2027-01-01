/-
The kernel of the every-mode first stage of the binary64 `atan2` (`zmK`): `s + L` is within `0.0011·2^-52·|f|` of the
result `f` in every rounding mode (`zmK_near`), for an operand `b` in `[1/2, 1]`.
-/
module

public import Mathri.Atan2.F64.AnyMode.ZFn
public import Mathri.Atan2.F64.CR.ZKerF
import Mathri.Atan2.F64.AnyMode.ZQuot
import Mathri.Atan2.F64.AnyMode.ZReal
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Real.Atan
import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Fast2Sum in any mode: `s = x + y` rounded, `e = (x - s) + y` rounded once. -/
private theorem f2sM (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (bx : |val x| ≤ 10) (bY : |val y| ≤ 10)
    (ho : val x = 0 ∨ (1 / 2 ^ 200 ≤ |val x| ∧ |val y| ≤ |val x|)) :
    Fin64 (ExecFloat.Binary.add x y m) ∧
      Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.sub x (ExecFloat.Binary.add x y m) m) y m) ∧
      |val (ExecFloat.Binary.add x y m) - (val x + val y)| ≤ |val x + val y| / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.add (ExecFloat.Binary.sub x (ExecFloat.Binary.add x y m) m) y m) -
        (val x + val y - val (ExecFloat.Binary.add x y m))| ≤
          |val x + val y - val (ExecFloat.Binary.add x y m)| / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      (val x = 0 → val (ExecFloat.Binary.add x y m) = val y) := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, es, bs⟩ := am_addM m fx fy bx bY (by norm_num)
  have vs := (addM_spec m fx fy (((abs_add_le _ _).trans (add_le_add bx bY)).trans (le_trans (by norm_num) big))).2
  have g : OnGrid (val x - val (ExecFloat.Binary.add x y m)) := by
    rw [vs]
    rcases ho with h | ⟨h1, h2⟩
    · rw [h, zero_add, roundAtM_of_onGrid m (onGrid_val fy), zero_sub]; exact onGrid_neg (onGrid_val fy)
    · exact f2s_first_onGrid m (onGrid_val fx) (onGrid_val fy) h2 (le_trans (by norm_num) h1)
  have v0 : val x = 0 → val (ExecFloat.Binary.add x y m) = val y := fun h => by
    rw [vs, h, zero_add, roundAtM_of_onGrid m (onGrid_val fy)]
  generalize ExecFloat.Binary.add x y m = s at *
  have bd : |val x - val s| ≤ 60 := by have := abs_sub (val x) (val s); linarith only [this, bx, bs]
  obtain ⟨fd, vd⟩ := subM_exact m fx fs (bd.trans (le_trans (by norm_num) big)) g
  have bd' : |val (ExecFloat.Binary.sub x s m)| ≤ 60 := by rw [vd]; exact bd
  obtain ⟨fe, ee, -⟩ := am_addM m fd fy bd' bY (by norm_num)
  rw [vd, show val x - val s + val y = val x + val y - val s by ring] at ee
  exact ⟨fs, fe, es, ee, v0⟩

/-- The angles of the quadrant and of the row in any mode; `F` the result's magnitude, `G` the row's angle. -/
private theorem zm_front (m : Mode) {F θ G Cs : ℝ} {c cl h l : Binary64} (hC : Z2C 1 c cl Cs) (fh : Fin64 h)
    (fl : Fin64 l) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 79 / 100) (hG : |G| = θ) (hT : |val h + val l - G| ≤ θ / 2 ^ 99)
    (hl : |val l| ≤ |val h| / 2 ^ 52) (hF : 1 / 2 ^ 100 ≤ F)
    (hθF : θ ≤ 11 / 10 * F) (hCF : Cs = 0 ∨ 3 / 4 ≤ F) :
    Fin64 (zmFront m h l c cl).1 ∧ Fin64 (zmFront m h l c cl).2 ∧
      |val (zmFront m h l c cl).2 - (Cs + G - val (zmFront m h l c cl).1)| ≤ F / 2 ^ 80 ∧
      |val (zmFront m h l c cl).2| ≤ F / 2 ^ 44 ∧ |val (zmFront m h l c cl).1| ≤ 6 ∧
      |val (zmFront m h l c cl).1| ≤ 8 * F ∧
      ((val c = 0 ∧ val (zmFront m h l c cl).1 = val h) ∨ 69 / 100 ≤ |val (zmFront m h l c cl).1|) := by
  obtain ⟨fc, fcl, hC⟩ := hC
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have t3 : (1 : ℝ) / 2 ^ 52 ≤ 0.0000001 := by norm_num
  have tη : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * F := by
    have := mul_le_mul_of_nonneg_left hF (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
    exact le_trans (by norm_num) this
  have hh : |val h| ≤ θ * (1 + 1 / 2 ^ 40) := by
    have h1 := abs_sub (val h + val l - G) (val l - G)
    rw [show val h + val l - G - (val l - G) = val h by ring] at h1
    have h2 := abs_sub (val l) G
    linarith only [h1, h2, hT, hl, hG, hθ0, abs_nonneg (val h)]
  have hh1 : |val h| ≤ 8 / 10 := by linarith only [hh, hθ1, t3]
  have hhF : |val h| ≤ 1.11 * F := by linarith only [hh, hθF, hF0]
  have hlF : |val l| ≤ 1.11 / 2 ^ 52 * F := by linarith only [hl, hhF]
  have hc : |val c| ≤ 4 ∧ |val c + val cl - Cs| ≤ 2 / 2 ^ 90 * F ∧ |val cl| ≤ 2 / 2 ^ 50 * F ∧ |val c| ≤ 5.4 * F ∧
      (val c = 0 ∨ 3 / 2 ≤ |val c|) ∧ |val cl| ≤ 1 := by
    rcases hC with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩
    · rw [c1, c2, c3]; simp only [add_zero, sub_zero, abs_zero]
      exact ⟨by norm_num, by positivity, by positivity, by positivity, .inl trivial, by norm_num⟩
    · have hF1 : 3 / 4 ≤ F := by
        rcases hCF with h0 | h0
        · rw [h0, sub_zero] at c1
          have := abs_sub (val c + val cl) (val cl)
          rw [show val c + val cl - val cl = val c by ring] at this
          linarith only [this, c1, c2, c3]
        · exact h0
      exact ⟨c4, by linarith only [c1, hF1], by linarith only [c2, hF1], by linarith only [c4, hF1],
        .inr (by linarith only [c3]), by linarith only [c2]⟩
  obtain ⟨c4, c1, c2, cF, c5, c6⟩ := hc
  obtain ⟨fs, fe, es, ee, e0⟩ := f2sM m fc fh (c4.trans (by norm_num)) (hh1.trans (by norm_num)) (by
    rcases c5 with h | h
    · exact .inl h
    · exact .inr ⟨le_trans (by norm_num) h, by linarith only [h, hh1]⟩)
  have hl1 : |val l| ≤ 1 := by linarith only [hl, hh1]
  obtain ⟨fa, ea, ba⟩ := am_addM m fcl fl c6 hl1 (by norm_num)
  have hsum := abs_add_le (val c) (val h)
  unfold zmFront
  dsimp only
  generalize ExecFloat.Binary.add c h m = s at *
  generalize ExecFloat.Binary.add (ExecFloat.Binary.sub c s m) h m = e at *
  generalize ExecFloat.Binary.add cl l m = a at *
  have ds : |val c + val h - val s| ≤ 6.6 / 2 ^ 52 * F := by
    rw [abs_sub_comm]; linarith only [es, hsum, cF, hhF, tη, hF0]
  have ds1 : |val c + val h - val s| ≤ 0.1 := by
    rw [abs_sub_comm]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 0.01 := by norm_num
    linarith only [es, hsum, c4, hh1, this]
  have be : |val e| ≤ 6.7 / 2 ^ 52 * F := by
    have := abs_le_of_sub ee; linarith only [this, ds, tη, hF0]
  have be1 : |val e| ≤ 1 := by
    have := abs_le_of_sub ee
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 0.01 := by norm_num
    linarith only [this, ds1, t]
  obtain ⟨fb, eb, -⟩ := am_addM m fa fe ba be1 (by norm_num)
  have h1 := abs_add_le (val cl) (val l)
  have h2 := abs_add_le (val a) (val e)
  have h3 := abs_le_of_sub ea
  have h4 := abs_le_of_sub eb
  have bsv := abs_le_of_sub es
  refine ⟨fs, fb, ?_, by linarith only [h1, h2, h3, h4, c2, hlF, be, tη, hF0], ?_, ?_, ?_⟩
  · rw [show val (ExecFloat.Binary.add a e m) - (Cs + G - val s) = (val (ExecFloat.Binary.add a e m) - (val a + val e)) +
      (val a - (val cl + val l)) + (val e - (val c + val h - val s)) + (val c + val cl - Cs) + (val h + val l - G) by ring]
    have j1 := abs_add4 (val (ExecFloat.Binary.add a e m) - (val a + val e)) (val a - (val cl + val l))
      (val e - (val c + val h - val s)) (val c + val cl - Cs)
    have j2 := abs_add_le ((val (ExecFloat.Binary.add a e m) - (val a + val e)) + (val a - (val cl + val l)) +
      (val e - (val c + val h - val s)) + (val c + val cl - Cs)) (val h + val l - G)
    linarith only [j1, j2, eb, ea, ee, c1, hT, hθF, h1, h2, h3, c2, hlF, be, ds, tη, hF0]
  · have t : (1 : ℝ) / 2 ^ 1000 ≤ 0.01 := by norm_num
    linarith only [bsv, hsum, c4, hh1, t]
  · linarith only [bsv, hsum, cF, hhF, tη, hF0]
  · rcases c5 with hc | hc
    · exact .inl ⟨hc, e0 hc⟩
    · right
      have k1 := abs_sub_abs_le_abs_sub (val c + val h) (val s)
      have k2 := abs_sub_abs_le_abs_sub (val c) (-val h)
      rw [sub_neg_eq_add, abs_neg] at k2
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 0.001 := by norm_num
      have k3 := abs_sub_comm (val c + val h) (val s)
      have k4 : |val c + val h - val s| ≤ 0.01 := by linarith only [k3, es, hsum, c4, hh1, t]
      linarith only [k1, k2, k4, hc, hh1]

private theorem coefW {W : A64CRWords} (hI : Z2Coef W 1) :
    (Fin64 (d64 W.wC3) ∧ |val (d64 W.wC3) - -1 / 3| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 W.wC5) ∧ |val (d64 W.wC5) - 1 / 5| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 W.wC7) ∧ |val (d64 W.wC7) - -1 / 7| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 W.wC9) ∧ |val (d64 W.wC9) - 1 / 9| ≤ 1 / 2 ^ 55) := by
  obtain ⟨h3, h5, h7, h9⟩ := hI
  rw [Z2Cf, one_mul] at h3 h5 h7 h9
  exact ⟨h3, h5, h7, h9⟩

/-- The polynomial in any mode. -/
private theorem zm_poly {W : A64CRWords} (hI : Z2Coef W 1) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 127) :
    Fin64 (ExecFloat.Binary.mul z (ExecFloat.Binary.mul z z m) m) ∧ Fin64 (zmP W m (ExecFloat.Binary.mul z z m)) ∧
      |val (zmP W m (ExecFloat.Binary.mul z z m))| ≤ 0.334 ∧
      |val (ExecFloat.Binary.mul z (ExecFloat.Binary.mul z z m) m)| ≤ 1 ∧
      |val (ExecFloat.Binary.mul z (ExecFloat.Binary.mul z z m) m) * val (zmP W m (ExecFloat.Binary.mul z z m)) -
        (Real.arctan (val z) - val z)| ≤ 0.00011 / 2 ^ 52 * |val z| + 1 / 2 ^ 900 ∧
      |val (ExecFloat.Binary.mul z (ExecFloat.Binary.mul z z m) m) * val (zmP W m (ExecFloat.Binary.mul z z m))| ≤
        0.000022 * |val z| + 1 / 2 ^ 900 := by
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩, ⟨f9, h9⟩⟩ := coefW hI
  have w : ∀ {v d : ℝ}, |v - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 2 → |v| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [this, h']
  have k3 := w h3 (by norm_num [abs_div]); have k5 := w h5 (by norm_num [abs_div])
  have k7 := w h7 (by norm_num [abs_div]); have k9 := w h9 (by norm_num [abs_div])
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  unfold zmP
  obtain ⟨fS, eS, bS⟩ := am_mulM m fz fz hz1 hz1 (by norm_num)
  obtain ⟨fT, eT, -⟩ := am_mulM m fz fS hz1 bS (by norm_num)
  generalize ExecFloat.Binary.mul z z m = S at *
  obtain ⟨fw, ew, bw⟩ := am_mulM m fS fS bS bS (by norm_num)
  obtain ⟨fu, eu, bu⟩ := am_fmaM m fS f9 f7 bS k9 k7 (by norm_num)
  obtain ⟨fv, ev, bv⟩ := am_fmaM m fS f5 f3 bS k5 k3 (by norm_num)
  obtain ⟨fP, eP, -⟩ := am_fmaM m fw fu fv bw bu bv (by norm_num)
  obtain ⟨r1, r2, r3, r4⟩ := zm_poly_real hz h3 h5 h7 h9 eS eT eu ev ew eP
  exact ⟨fT, fP, r1, r2, r3, r4⟩

/-- **The kernel** in any mode. -/
theorem zmK_near {W : A64CRWords} (hI : Z2Coef W 1) (m : Mode) {σ Cs f : ℝ} {t h l c cl as bs a b : Binary64}
    (hA : Z2Arg 1 σ Cs f t h l c cl as bs a b) (hb1 : 1 / 2 ≤ val b) (hb2 : val b ≤ 1) :
    Fin64 (zmK W m t h l c cl as bs a b).1 ∧ Fin64 (zmK W m t h l c cl as bs a b).2 ∧
      |val (zmK W m t h l c cl as bs a b).1 + val (zmK W m t h l c cl as bs a b).2 - f| ≤ 0.0011 / 2 ^ 52 * |f| ∧
      |val (zmK W m t h l c cl as bs a b).2| ≤ 1 / 4000 * |f| ∧ 1 / 2 ^ 63 ≤ |f| ∧ |f| ≤ 4 := by
  have hb : 0 < val b := by linarith only [hb1]
  have hq1 : val a / val b ≤ 1 := (div_le_one hb).2 hA.ab
  obtain ⟨hf, hH, hHF, hθ0, hθ1, hθF, hT, hl, hF0, -, hh⟩ :=
    z2_pre (by norm_num) hA.hσ hA.q0 hq1 hA.at_ hA.hf hA.hAF
  have sg : |σ| = 1 := by rcases hA.hσ with h | h <;> rw [h] <;> norm_num
  have q0 : 0 < val a / val b := lt_of_lt_of_le (by positivity) hA.q0
  have a2 : val a ≤ 2 * |f| := by
    have h1 := hA.hAF
    have lo := Mathri.Real.div_one_add_sq_le_arctan q0.le
    have h2 : val a / val b / 2 ≤ val a / val b / (1 + (val a / val b) ^ 2) :=
      div_le_div_of_nonneg_left q0.le (by positivity) (by nlinarith only [q0, hq1])
    have h3 : val a ≤ val a / val b := by
      rw [le_div_iff₀ hb]; have := mul_le_mul_of_nonneg_left hb2 hA.a0.le; linarith only [this]
    linarith only [h1, lo, h2, h3]
  have ht : 0 ≤ val t ∧ val t ≤ 1 := by
    rcases hA.at_ with ⟨h0, -⟩ | ⟨h0, h1, -⟩
    · rw [h0]; norm_num
    · exact ⟨le_trans (by positivity) h0, h1⟩
  have hsp : val t = 0 ∨ |val a - val t * val b| ≤ 0.28 * val a := by
    rcases hA.at_ with ⟨h0, -⟩ | ⟨h0, h1, h2, -⟩
    · exact .inl h0
    · right
      have e : val a - val t * val b = (val a / val b - val t) * val b := by field_simp
      rw [e, abs_mul, abs_of_pos hb]
      have k := (abs_le.1 h2).1
      have k2 := mul_le_mul_of_nonneg_right h2 hb.le
      have k3 := mul_le_mul_of_nonneg_right k hb.le
      have k4 : (val a / val b - val t) * val b = val a - val t * val b := e.symm
      have k5 := mul_nonneg ht.1 hb.le
      linarith only [k2, k3, k4, k5]
  obtain ⟨fz, fR, fr, k1, k2, k3, bR, br⟩ := zm_quot m hA.hσ hA.ft hA.fas hA.fbs hA.fa hA.fb hA.va hA.vb hA.ab hA.gt
    ht.1 ht.2 hsp hA.q0 hb1 hb2
  have eH : σ * ((val a - val t * val b) / (val t * val a + val b)) =
      σ * (val a / val b - val t) / (1 + val t * (val a / val b)) := by
    have h1 : val t * val a + val b ≠ 0 := by have := mul_nonneg ht.1 hA.a0.le; positivity
    have h2 : 1 + val t * (val a / val b) ≠ 0 := by have := mul_nonneg ht.1 q0.le; positivity
    field_simp; ring
  have aH : |(val a - val t * val b) / (val t * val a + val b)| =
      |σ * (val a / val b - val t) / (1 + val t * (val a / val b))| := by
    rw [← eH, abs_mul, sg, one_mul]
  rw [eH] at k1 k2
  rw [aH] at k2
  have hG : |σ * (1 * Real.arctan (val t))| = Real.arctan (val t) := by
    rw [abs_mul, sg, one_mul, one_mul, abs_of_nonneg hθ0]
  rw [one_mul] at hHF hθF
  obtain ⟨ffh, ffl, p1, p2, p3, p4, p5⟩ := zm_front m hA.hC hA.fh hA.fl hθ0 hθ1 hG hT hl
    (le_trans (by norm_num) hF0) hθF (by have := hA.hCF; rwa [mul_one] at this)
  unfold zmK zmEnd
  dsimp only
  generalize (zmQuot m t as bs a b).1 = z at *
  generalize (zmQuot m t as bs a b).2.1 = R at *
  generalize (zmQuot m t as bs a b).2.2 = r at *
  generalize (zmFront m h l c cl).1 = fh at *
  generalize (zmFront m h l c cl).2 = fl at *
  generalize σ * (val a / val b - val t) / (1 + val t * (val a / val b)) = H at *
  have hF1 := hA.hF1
  have hF' : 0 < |f| := lt_of_lt_of_le (by positivity) hF0
  have a1 : val a ≤ 1 := hA.ab.trans hb2
  have hH0 := abs_nonneg H
  have hzb := abs_le_of_sub k2
  have hz1 : |val z| ≤ 1 / 127 := by linarith only [hzb, hH, a1]
  have hzF : |val z| ≤ 1.02 * |f| := by linarith only [hzb, hHF, a2, hF']
  have tη : (1 : ℝ) / 2 ^ 1000 ≤ |f| / 2 ^ 100 := by
    have := div_le_div_of_nonneg_right hF0 (show (0 : ℝ) ≤ 2 ^ 100 by positivity)
    exact le_trans (by norm_num) this
  -- the small terms
  obtain ⟨fx, ex, -⟩ := am_fmaM m fR fr ffl bR br (show |val fl| ≤ 1 by linarith only [p2, hF1]) (by norm_num)
  have hx1 := abs_add_le (val R * val r) (val fl)
  have hx : |val (ExecFloat.Binary.fma R r fl m) - (Cs + σ * (1 * Real.arctan (val t)) - val fh + H - val z)| ≤
      |f| / 2 ^ 72 := by
    rw [show val (ExecFloat.Binary.fma R r fl m) - (Cs + σ * (1 * Real.arctan (val t)) - val fh + H - val z) =
      (val (ExecFloat.Binary.fma R r fl m) - (val R * val r + val fl)) +
        (val fl - (Cs + σ * (1 * Real.arctan (val t)) - val fh)) + (val z + val R * val r - H) by ring]
    have j := abs_add_three (val (ExecFloat.Binary.fma R r fl m) - (val R * val r + val fl))
      (val fl - (Cs + σ * (1 * Real.arctan (val t)) - val fh)) (val z + val R * val r - H)
    linarith only [j, ex, hx1, p1, p2, k1, k3, a2, tη, hF']
  have hxs : |val (ExecFloat.Binary.fma R r fl m)| ≤ |f| / 2 ^ 40 := by
    have := abs_le_of_sub ex; linarith only [this, hx1, k3, p2, a2, tη, hF']
  generalize ExecFloat.Binary.fma R r fl m = x1 at *
  -- the leading sum
  obtain ⟨fs, fe, es, ee, -⟩ := f2sM m ffh fz (p3.trans (by norm_num)) (hz1.trans (by norm_num)) (by
    rcases p5 with ⟨-, h1⟩ | h1
    · rw [h1]
      rcases hh with ⟨-, h2⟩ | ⟨h2, h3⟩
      · exact .inl h2
      · exact .inr ⟨le_trans (by norm_num) h2, by linarith only [hzb, h2, h3, a1, hH]⟩
    · exact .inr ⟨le_trans (by norm_num) h1, by linarith only [hz1, h1]⟩)
  have hfz := abs_add_le (val fh) (val z)
  obtain ⟨fT, fP, bP, bT, c1, c2⟩ := zm_poly hI m fz hz1
  generalize ExecFloat.Binary.mul z (ExecFloat.Binary.mul z z m) m = T at *
  generalize zmP W m (ExecFloat.Binary.mul z z m) = P at *
  have bx1 : |val x1| ≤ 1 := by linarith only [hxs, hF1]
  obtain ⟨fL1, e1, bL1⟩ := am_fmaM m fT fP fx bT bP bx1 (by norm_num)
  generalize ExecFloat.Binary.fma T P x1 m = L1 at *
  generalize ExecFloat.Binary.add fh z m = s at *
  generalize ExecFloat.Binary.add (ExecFloat.Binary.sub fh s m) z m = e at *
  have be : |val e| ≤ 1 := by
    have k := abs_le_of_sub ee
    rw [abs_sub_comm] at es
    have t' : (1 : ℝ) / 2 ^ 1000 ≤ 0.01 := by norm_num
    linarith only [k, es, hfz, p3, hz1, t']
  obtain ⟨fL, e2, -⟩ := am_addM m fL1 fe bL1 be (by norm_num)
  have r := zm_sum_real (F := |f|) (f0 := Cs + σ * (1 * Real.arctan (val t))) (le_trans (by norm_num) hF0) hF1 a2
    (by linarith only [hHF]) hH k2 hz1 c1 c2 (by linarith only [hfz, p4, hzF, hF']) es ee hx hxs e1 e2
  rw [show Cs + σ * (1 * Real.arctan (val t)) + Real.arctan H = f by rw [hf]; ring] at r
  exact ⟨fs, fL, r.1, r.2, hF0, hF1⟩

end Mathri.Atan2.F64.AnyMode
