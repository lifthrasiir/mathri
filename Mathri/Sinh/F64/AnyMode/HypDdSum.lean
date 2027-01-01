/-
`X·cosh R + Y·sinh R` as `hdTop + hdLow` in any rounding mode, for double-doubles `X` and `Y` (`hdSum_spec`): the
product `Y·g` is exact in two parts, and everything else beside `X` is below `2^-19`, so the error is within
`9·2^-72` of the size `K` of both.
-/
module

public import Mathri.Sinh.F64.AnyMode.HypDdFn
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.Sinh.F64.AnyMode.HypSum

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

local notation "e₅₂" => (1 / 4503599627370496 : ℝ)

/-- The algebra: what is computed, less the value, by the errors of its parts. -/
private theorem sum_real {x1 x2 y1 y2 g d r C S P pe T e f1 f2 t f3 f4 x' l Xs Ys R c s K : ℝ} (K0 : 1 ≤ K)
    (bx : |x1| ≤ 1001 / 1000 * K) (bxe : |x2| ≤ K / 2 ^ 41) (hx : |x1 + x2 - Xs| ≤ K / 2 ^ 73 * (1002 / 1000)) (bX : |Xs| ≤ K)
    (by' : |y1| ≤ 1001 / 1000 * K) (bye : |y2| ≤ K / 2 ^ 41) (hy : |y1 + y2 - Ys| ≤ K / 2 ^ 73 * (1002 / 1000))
    (bd : |d| ≤ 1 / 2 ^ 49) (hgd : |g + d - R| ≤ 1 / 2 ^ 100) (bR : |R| ≤ 13541 / 10 ^ 7)
    (br : |r| ≤ 13542 / 10 ^ 7) (hr : |r - R| ≤ 14 / 10 / 2 ^ 62)
    (hC : |C - c| ≤ 5 / 2 ^ 72) (bC : |C| ≤ 93 / 10 ^ 8) (hS : |S - s| ≤ 1 / 2 ^ 78) (bS : |S| ≤ 1 / 2 ^ 31)
    (hpe : |pe - (y1 * g - P)| ≤ K / 2 ^ 99) (bpe : |y1 * g - P| ≤ K / 2 ^ 60)
    (he : |e - (x1 + P - T)| ≤ K / 2 ^ 99) (be : |x1 + P - T| ≤ K / 2 ^ 51)
    (h1 : |f1 - (y1 * d + pe)| ≤ e₅₂ * |y1 * d + pe| + 1 / 2 ^ 199)
    (h2 : |f2 - (x2 + e)| ≤ e₅₂ * |x2 + e| + 1 / 2 ^ 199) (ht : |t - (f1 + f2)| ≤ e₅₂ * |f1 + f2| + 1 / 2 ^ 199)
    (h3 : |f3 - (y2 * r + t)| ≤ e₅₂ * |y2 * r + t| + 1 / 2 ^ 199)
    (h4 : |f4 - (y1 * S + f3)| ≤ e₅₂ * |y1 * S + f3| + 1 / 2 ^ 199)
    (hx' : |x' - (x1 + x2)| ≤ e₅₂ * |x1 + x2| + 1 / 2 ^ 199)
    (hl : |l - (x' * C + f4)| ≤ e₅₂ * |x' * C + f4| + 1 / 2 ^ 199) :
    |T + l - (Xs * (1 + c) + Ys * (R + s))| ≤ 9 / 2 ^ 72 * K ∧ |l| ≤ 97 / 10 ^ 8 * K := by
  have Kp : 0 < K := by linarith only [K0]
  -- the sizes
  have b1 : |y1 * d + pe| ≤ K / 2 ^ 48 := by
    have a := abs_add_le (y1 * d) pe
    have b := pm by' bd
    have c := abs_le_of_sub hpe
    norm_num [-abs_mul] at a b c bpe ⊢; linarith only [a, b, c, bpe, Kp]
  have c1 := abs_le_of_sub h1
  have b2 : |x2 + e| ≤ K / 2 ^ 40 := by
    have a := abs_add_le x2 e
    have c := abs_le_of_sub he
    norm_num [-abs_mul] at a c be bxe ⊢; linarith only [a, c, be, bxe, Kp]
  have c2 := abs_le_of_sub h2
  have bt : |f1 + f2| ≤ K / 2 ^ 39 := by
    have a := abs_add_le f1 f2
    norm_num [-abs_mul] at a b1 b2 c1 c2 ⊢; linarith only [a, b1, b2, c1, c2, K0]
  have ct := abs_le_of_sub ht
  have b3 : |y2 * r + t| ≤ K / 2 ^ 38 := by
    have a := abs_add_le (y2 * r) t
    have b := pm bye br
    norm_num [-abs_mul] at a b bt ct ⊢; linarith only [a, b, bt, ct, K0]
  have c3 := abs_le_of_sub h3
  have b4 : |y1 * S + f3| ≤ K / 2 ^ 30 := by
    have a := abs_add_le (y1 * S) f3
    have b := pm by' bS
    norm_num [-abs_mul] at a b b3 c3 ⊢; linarith only [a, b, b3, c3, K0]
  have c4 := abs_le_of_sub h4
  have bx' : |x1 + x2| ≤ 1002 / 1000 * K := by
    have a := abs_add_le x1 x2
    norm_num [-abs_mul] at a bx bxe ⊢; linarith only [a, bx, bxe, Kp]
  have cx := abs_le_of_sub hx'
  have cx' : |x'| ≤ 1003 / 1000 * K := by norm_num at cx bx' ⊢; linarith only [cx, bx', K0]
  have bl : |x' * C + f4| ≤ 96 / 10 ^ 8 * K := by
    have a := abs_add_le (x' * C) f4
    have b := pm cx' bC
    norm_num [-abs_mul] at a b b4 c4 ⊢; linarith only [a, b, b4, c4, K0]
  have cl := abs_le_of_sub hl
  refine ⟨?_, by norm_num [-abs_mul] at cl bl ⊢; linarith only [cl, bl, K0]⟩
  -- the errors
  have hxX : |x' - Xs| ≤ 1003 / 1000 * K / 2 ^ 52 := by
    have a := abs_add_le (x' - (x1 + x2)) (x1 + x2 - Xs)
    rw [show x' - (x1 + x2) + (x1 + x2 - Xs) = x' - Xs by ring] at a
    norm_num at a hx' bx' hx ⊢; linarith only [a, hx', bx', hx, K0]
  have hyY : |Ys - y1| ≤ 1001 / 1000 * K / 2 ^ 41 := by
    have a := abs_sub y2 (y1 + y2 - Ys)
    rw [show y2 - (y1 + y2 - Ys) = Ys - y1 by ring] at a
    norm_num at a bye hy ⊢; linarith only [a, bye, hy, Kp]
  have bs : |s| ≤ 1 / 2 ^ 31 * (1001 / 1000) := by
    have a := abs_sub S (S - s)
    rw [show S - (S - s) = s by ring] at a
    norm_num at a hS bS ⊢; linarith only [a, hS, bS]
  have m1 := pm by' hgd
  have m2 := pm hy bR
  have m3 := pm bye hr
  have m4 := pm hxX bC
  have m5 := pm bX hC
  have m6 := pm by' hS
  have m7 := pm hyY bs
  have E : T + l - (Xs * (1 + c) + Ys * (R + s)) =
      ((((x1 + x2 - Xs) + y1 * (g + d - R)) + ((y1 + y2 - Ys) * R + y2 * (r - R))) +
        ((((x' - Xs) * C + Xs * (C - c)) + (y1 * (S - s) - (Ys - y1) * s)) + (l - (x' * C + f4)))) +
      ((((f4 - (y1 * S + f3)) + (f3 - (y2 * r + t))) + ((t - (f1 + f2)) + (f1 - (y1 * d + pe)))) +
        ((f2 - (x2 + e)) + ((pe - (y1 * g - P)) + (e - (x1 + P - T))))) := by ring
  rw [E]
  clear E
  have t4 : ∀ a b c d : ℝ, |a + b + (c + d)| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    have h1 := abs_add_le (a + b) (c + d)
    have h2 := abs_add_le a b
    have h3 := abs_add_le c d
    linarith only [h1, h2, h3]
  refine (abs_add_le _ _).trans ?_
  have n1 := abs_add_le (((x1 + x2 - Xs) + y1 * (g + d - R)) + ((y1 + y2 - Ys) * R + y2 * (r - R)))
    ((((x' - Xs) * C + Xs * (C - c)) + (y1 * (S - s) - (Ys - y1) * s)) + (l - (x' * C + f4)))
  have n2 := t4 (x1 + x2 - Xs) (y1 * (g + d - R)) ((y1 + y2 - Ys) * R) (y2 * (r - R))
  have n3 := abs_add_le (((x' - Xs) * C + Xs * (C - c)) + (y1 * (S - s) - (Ys - y1) * s)) (l - (x' * C + f4))
  have n4 := abs_add_le ((x' - Xs) * C + Xs * (C - c)) (y1 * (S - s) - (Ys - y1) * s)
  have n5 := abs_add_le ((x' - Xs) * C) (Xs * (C - c))
  have n6 := abs_sub (y1 * (S - s)) ((Ys - y1) * s)
  have n7 := abs_add_le (((f4 - (y1 * S + f3)) + (f3 - (y2 * r + t))) + ((t - (f1 + f2)) + (f1 - (y1 * d + pe))))
    ((f2 - (x2 + e)) + ((pe - (y1 * g - P)) + (e - (x1 + P - T))))
  have n8 := t4 (f4 - (y1 * S + f3)) (f3 - (y2 * r + t)) (t - (f1 + f2)) (f1 - (y1 * d + pe))
  have n9 := abs_add_le (f2 - (x2 + e)) ((pe - (y1 * g - P)) + (e - (x1 + P - T)))
  have n10 := abs_add_le (pe - (y1 * g - P)) (e - (x1 + P - T))
  have n11 : |(((x1 + x2 - Xs) + y1 * (g + d - R)) + ((y1 + y2 - Ys) * R + y2 * (r - R))) +
      ((((x' - Xs) * C + Xs * (C - c)) + (y1 * (S - s) - (Ys - y1) * s)) + (l - (x' * C + f4)))| ≤
      895 / 100 / 2 ^ 72 * K := by
    refine n1.trans ?_
    have := (add_le_add n2 (n3.trans (add_le_add_left (n4.trans (add_le_add n5 n6)) _)))
    refine this.trans ?_
    norm_num [-abs_mul] at m1 m2 m3 m4 m5 m6 m7 hx hl bl ⊢
    linarith only [m1, m2, m3, m4, m5, m6, m7, hx, hl, bl, K0]
  have n12 : |(((f4 - (y1 * S + f3)) + (f3 - (y2 * r + t))) + ((t - (f1 + f2)) + (f1 - (y1 * d + pe)))) +
      ((f2 - (x2 + e)) + ((pe - (y1 * g - P)) + (e - (x1 + P - T))))| ≤ 5 / 100 / 2 ^ 72 * K := by
    refine n7.trans ((add_le_add n8 (n9.trans (add_le_add_right n10 _))).trans ?_)
    norm_num [-abs_mul] at h4 b4 h3 b3 ht bt h1 b1 h2 b2 hpe he ⊢
    linarith only [h4, b4, h3, b3, ht, bt, h1, b1, h2, b2, hpe, he, K0]
  norm_num at n11 n12 ⊢; linarith only [n11, n12]

private theorem rfma (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        e₅₂ * |val a * val b + val c| + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := fmaM_val m ha hb hc h
  exact ⟨f, weakM (by rw [v]; exact roundAtM_err m _)⟩

private theorem radd (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a + val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ e₅₂ * |val a + val b| + 1 / 2 ^ 199 := by
  obtain ⟨f, e⟩ := addM_err m ha hb h
  exact ⟨f, weakM e⟩

/-- **The sum**, for `X` and `Y` of size `K`. -/
theorem hdSum_spec (m : Mode) {X Y : Binary64 × Binary64} {g d r C S : Binary64} {Xs Ys R c s K : ℝ} (K0 : 1 ≤ K)
    (K1 : K ≤ 2 ^ 60) (fx1 : Fin64 X.1) (fx2 : Fin64 X.2) (fy1 : Fin64 Y.1) (fy2 : Fin64 Y.2) (fg : Fin64 g)
    (fd : Fin64 d) (fr : Fin64 r) (fC : Fin64 C) (fS : Fin64 S)
    (bx : |val X.1| ≤ 1001 / 1000 * K) (bxe : |val X.2| ≤ K / 2 ^ 41) (hx : |val X.1 + val X.2 - Xs| ≤ K / 2 ^ 73 * (1002 / 1000))
    (bX : |Xs| ≤ K) (by' : |val Y.1| ≤ 1001 / 1000 * K) (bye : |val Y.2| ≤ K / 2 ^ 41)
    (hy : |val Y.1 + val Y.2 - Ys| ≤ K / 2 ^ 73 * (1002 / 1000)) (bxl : 2 / 1000 ≤ |val X.1|)
    (hxy : |val Y.1| * (1355 / 10 ^ 6) ≤ |val X.1|)
    (bg : |val g| ≤ 13542 / 10 ^ 7) (bd : |val d| ≤ 1 / 2 ^ 49) (hgd : |val g + val d - R| ≤ 1 / 2 ^ 100)
    (bR : |R| ≤ 13541 / 10 ^ 7) (br : |val r| ≤ 13542 / 10 ^ 7) (hr : |val r - R| ≤ 14 / 10 / 2 ^ 62)
    (hC : |val C - c| ≤ 5 / 2 ^ 72) (bC : |val C| ≤ 93 / 10 ^ 8) (hS : |val S - s| ≤ 1 / 2 ^ 78)
    (bS : |val S| ≤ 1 / 2 ^ 31) :
    Fin64 (hdTop m X Y g) ∧ Fin64 (hdLow m X Y g d r C S) ∧ |val (hdTop m X Y g)| ≤ 101 / 100 * K ∧
      |val (hdTop m X Y g) + val (hdLow m X Y g d r C S) - (Xs * (1 + c) + Ys * (R + s))| ≤ 9 / 2 ^ 72 * K ∧
      |val (hdLow m X Y g d r C S)| ≤ 97 / 10 ^ 8 * K := by
  have Kp : 0 < K := by linarith only [K0]
  have big : ∀ {a : ℝ}, |a| ≤ 8 * K → |a| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans <| by
    have : (2 : ℝ) ^ 63 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at K1; norm_num at this ⊢; linarith only [this, K1]
  have b900 : ∀ {a : ℝ}, |a| ≤ 8 * K → |a| ≤ 2 ^ 900 := fun h => h.trans <| by
    have : (2 : ℝ) ^ 63 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    norm_num at K1; norm_num at this ⊢; linarith only [this, K1]
  have p0 := pm by' bg
  have p0' : |val Y.1 * val g| ≤ 1356 / 10 ^ 6 * K := by
    norm_num [-abs_mul] at p0 ⊢; linarith only [p0, Kp]
  obtain ⟨fP, eP⟩ := mulM_err m fy1 fg (big (by linarith only [p0', Kp]))
  have eP := weakM eP
  unfold hdTop hdLow
  dsimp only
  set P := ExecFloat.Binary.mul Y.1 g m
  have bP : |val P| ≤ 1357 / 10 ^ 6 * K := by
    have := abs_le_of_sub eP; norm_num [-abs_mul] at this p0' ⊢; linarith only [this, p0', K0]
  have hPX : |val P| ≤ |val X.1| := by
    have a := abs_le_of_sub eP
    have b : |val Y.1 * val g| ≤ |val Y.1| * (13542 / 10 ^ 7) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left bg (abs_nonneg _)
    have c := abs_nonneg (val Y.1)
    norm_num [-abs_mul] at a b hxy bxl ⊢; linarith only [a, b, hxy, bxl, c]
  have bxP : |val X.1 + val P| ≤ 1003 / 1000 * K := by
    have := abs_add_le (val X.1) (val P); linarith only [this, bx, bP, Kp]
  obtain ⟨fT, fe, eT, ee⟩ := sumTail m fx1 fP (b900 (by linarith only [bx, Kp])) (b900 (by linarith only [bP, Kp]))
    (.inr ⟨hPX, le_trans (by norm_num) bxl⟩) (isSum_add fP) (isSum_add fP)
  set T := ExecFloat.Binary.add X.1 P m
  set e := ExecFloat.Binary.add (ExecFloat.Binary.sub X.1 T m) P m
  have be : |val X.1 + val P - val T| ≤ K / 2 ^ 51 := by
    rw [abs_sub_comm]; norm_num at eT bxP ⊢; linarith only [eT, bxP, K0]
  have ee' : |val e - (val X.1 + val P - val T)| ≤ K / 2 ^ 99 := by
    norm_num at ee bxP ⊢; linarith only [ee, bxP, K0]
  have ce := abs_le_of_sub ee'
  have bpe : |val Y.1 * val g - val P| ≤ K / 2 ^ 60 := by
    rw [abs_sub_comm]; norm_num [-abs_mul] at eP p0' ⊢; linarith only [eP, p0', K0]
  have vn := val_neg fP
  have bpe' : |val Y.1 * val g + val (-P)| ≤ K / 2 ^ 60 := by rw [vn, ← sub_eq_add_neg]; exact bpe
  obtain ⟨fpe, epe⟩ := rfma m fy1 fg (neg_fin fP) (big (by norm_num [-abs_mul] at bpe' ⊢; linarith only [bpe', Kp]))
  rw [vn, ← sub_eq_add_neg] at epe
  set pe := ExecFloat.Binary.fma Y.1 g (-P) m
  have epe' : |val pe - (val Y.1 * val g - val P)| ≤ K / 2 ^ 99 := by
    norm_num [-abs_mul] at epe bpe ⊢; linarith only [epe, bpe, K0]
  have cpe := abs_le_of_sub epe'
  have tr : ∀ {a b : ℝ}, |a| ≤ 2 * K → |b| ≤ 2 * K → |a + b| ≤ 8 * K := fun ha hb =>
    (abs_add_le _ _).trans (by linarith only [ha, hb, Kp])
  have up : ∀ {v w : ℝ}, |v - w| ≤ e₅₂ * |w| + 1 / 2 ^ 199 → |v| ≤ 1001 / 1000 * |w| + 1 / 1000 := fun h => by
    have := abs_le_of_sub h; norm_num at this ⊢; linarith only [this, abs_nonneg ‹ℝ›]
  have q1 := pm by' bd
  have z1 : |val Y.1 * val d| ≤ K / 1000 := by norm_num [-abs_mul] at q1 ⊢; linarith only [q1, Kp]
  have z2 : |val pe| ≤ K / 1000 := by norm_num at cpe bpe ⊢; linarith only [cpe, bpe, Kp]
  obtain ⟨f1, e1⟩ := rfma m fy1 fd fpe (big (tr (by linarith only [z1, Kp]) (by linarith only [z2, Kp])))
  have z3 : |val X.2| ≤ K / 1000 := by norm_num at bxe ⊢; linarith only [bxe, Kp]
  have z4 : |val e| ≤ K / 1000 := by norm_num at ce be ⊢; linarith only [ce, be, Kp]
  obtain ⟨f2, e2⟩ := radd m fx2 fe (big (tr (by linarith only [z3, Kp]) (by linarith only [z4, Kp])))
  have y1 := (up e1).trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) _)
  have y2 := (up e2).trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) _)
  have y1' : |val (ExecFloat.Binary.fma Y.1 d pe m)| ≤ K / 100 := by linarith only [y1, z1, z2, K0]
  have y2' : |val (ExecFloat.Binary.add X.2 e m)| ≤ K / 100 := by linarith only [y2, z3, z4, K0]
  obtain ⟨ft, et⟩ := radd m f1 f2 (big (tr (by linarith only [y1', Kp]) (by linarith only [y2', Kp])))
  have y3 := (up et).trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) _)
  set t := ExecFloat.Binary.add (ExecFloat.Binary.fma Y.1 d pe m) (ExecFloat.Binary.add X.2 e m) m
  have y3' : |val t| ≤ K / 30 := by linarith only [y3, y1', y2', K0]
  have q3 := pm bye br
  have z5 : |val Y.2 * val r| ≤ K / 1000 := by norm_num [-abs_mul] at q3 ⊢; linarith only [q3, Kp]
  obtain ⟨f3, e3⟩ := rfma m fy2 fr ft (big (tr (by linarith only [z5, Kp]) (by linarith only [y3', Kp])))
  have y4 := (up e3).trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) _)
  set F3 := ExecFloat.Binary.fma Y.2 r t m
  have y4' : |val F3| ≤ K / 20 := by linarith only [y4, y3', z5, K0]
  have q4 := pm by' bS
  have z6 : |val Y.1 * val S| ≤ K / 1000 := by norm_num [-abs_mul] at q4 ⊢; linarith only [q4, Kp]
  obtain ⟨f4, e4⟩ := rfma m fy1 fS f3 (big (tr (by linarith only [z6, Kp]) (by linarith only [y4', Kp])))
  have y5 := (up e4).trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) _)
  set F4 := ExecFloat.Binary.fma Y.1 S F3 m
  have y5' : |val F4| ≤ K / 10 := by linarith only [y5, y4', z6, K0]
  obtain ⟨fx', ex'⟩ := radd m fx1 fx2 (big (tr (by linarith only [bx, Kp]) (by linarith only [z3, Kp])))
  have y6 := (up ex').trans (add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) _)
  set x' := ExecFloat.Binary.add X.1 X.2 m
  have y6' : |val x'| ≤ 11 / 10 * K := by linarith only [y6, bx, z3, K0]
  have q5 := pm y6' bC
  have z7 : |val x' * val C| ≤ K / 1000 := by norm_num [-abs_mul] at q5 ⊢; linarith only [q5, Kp]
  obtain ⟨fl, el⟩ := rfma m fx' fC f4 (big (tr (by linarith only [z7, Kp]) (by linarith only [y5', Kp])))
  refine ⟨fT, fl, ?_, sum_real K0 bx bxe hx bX by' bye hy bd hgd bR br hr hC bC hS bS epe' bpe ee' be e1 e2 et e3 e4
    ex' el⟩
  have := abs_le_of_sub eT; norm_num at this bxP ⊢; linarith only [this, bxP, K0]

end Mathri.Sinh
