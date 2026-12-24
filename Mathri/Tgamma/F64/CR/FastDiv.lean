/-
The quotient of the fast paths of the correctly rounded binary64 `tgamma`:
`Mathri.Tgamma.ddDiv` on operands whose quotient may be as large as `2^130` (`tiny x` divides by
`x` itself, down to `2^-106`), with a bound on the low part of the quotient (`fd_div`), and the
quotient of two approximations (`fd_ratio`).
-/
module

public import Mathri.Lgamma.F64.CR.FastDD
public import Mathri.Tgamma.F64.Div
import Mathri.F64.EFT
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma

set_option exponentiation.threshold 2000

/-- TwoProduct, exact, for factors from `2^-400` to `2^200`. -/
private theorem fd_tp (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : 1 / 2 ^ 400 ≤ |val a|) (ha : |val a| ≤ 2 ^ 200) (hb0 : 1 / 2 ^ 400 ≤ |val b|)
    (hb : |val b| ≤ 2 ^ 200) :
    Fin64 (pdTP nf a b (a * b)) ∧ val (pdTP nf a b (a * b)) = val a * val b - val (a * b) := by
  have e1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 400 := by norm_num
  have e2 : (2 : ℝ) ^ 200 ≤ 2 ^ (500 : ℤ) := by norm_num
  have hab : |val a * val b| ≤ 2 ^ 400 := by
    rw [abs_mul]
    have := mul_le_mul ha hb (abs_nonneg _) (by positivity)
    exact this.trans (le_of_eq (by rw [← pow_add]))
  have hab' : |val a * val b| ≤ 2 ^ (1000 : ℤ) := hab.trans (by norm_num)
  obtain ⟨fm, fd, vd⟩ := dkP_spec fa fb (e1.trans ha0) (ha.trans e2) (e1.trans hb0)
    (hb.trans e2) hab'
  cases nf
  · have hn := neg_fin fm
    have vn := val_neg fm
    have hg : OnGrid (val a * val b + val (-(a * b))) := by
      rw [vn, ← sub_eq_add_neg, ← vd]; exact onGrid_val fd
    have hff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := by
      refine fma_fin fa fb hn ?_
      rw [vn, ← sub_eq_add_neg, ← vd]
      have h1 := rerr (val a * val b)
      rw [← mul_val fm] at h1
      rw [vd, abs_sub_comm]
      have h2 : (1 : ℝ) / 2 ^ 53 * 2 ^ 400 + 1 / 2 ^ 1000 ≤ 2 ^ (1023 : ℤ) := by norm_num
      have h3 := mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      linarith only [h1, h2, h3]
    refine ⟨hff, ?_⟩
    show val (ExecFloat.Binary.fma a b (-(a * b))) = _
    rw [fma_exact hff hg, vn]; ring
  · exact ⟨fd, vd⟩

/-- A quotient, rounded. -/
private theorem fd_q {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hb : val b ≠ 0)
    (h : |val a / val b| ≤ 2 ^ 900) :
    Fin64 (a / b) ∧ |val (a / b) - val a / val b| ≤
      1 / 2 ^ 53 * |val a / val b| + 1 / 2 ^ 1000 := by
  have f := div_fin fa fb hb (h.trans (by norm_num))
  exact ⟨f, by rw [div_val fb f]; exact rerr _⟩

private theorem fd_abs {x y e : ℝ} (h : |x - y| ≤ e) : |x| ≤ |y| + e := by
  have := abs_sub_abs_le_abs_sub x y
  linarith only [this, h]

private theorem fd_scale {x c d M : ℝ} (h : |x| ≤ c * M) (hcd : c ≤ d) (hM : 0 ≤ M) :
    |x| ≤ d * M := h.trans (mul_le_mul_of_nonneg_right hcd hM)

/-- One rounding of a value within `c·M`: the error is `(c/2^53 + 2^-900)·M`. -/
private theorem fd_rnd {v z c M : ℝ} (h : |v - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000)
    (hz : |z| ≤ c * M) (hM : 1 / 2 ^ 60 ≤ M) :
    |v - z| ≤ (c / 2 ^ 53 + 1 / 2 ^ 900) * M := by
  have h1 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have h2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * M := by
    have := mul_le_mul_of_nonneg_left hM (show (0 : ℝ) ≤ 1 / 2 ^ 900 by positivity)
    exact le_trans (by norm_num) this
  have e : (c / 2 ^ 53 + 1 / 2 ^ 900) * M = 1 / 2 ^ 53 * (c * M) + 1 / 2 ^ 900 * M := by ring
  linarith only [h, h1, h2, e]

/-- **The double-double quotient**, for a quotient up to `2^130`: within `2^-85`, relative, with a
low part of at most `(2^-53 + α + β)·|q1|`, where `α`, `β` bound the low parts. -/
theorem fd_div (nf : Bool) {nh nl dh dl : Binary64} (fnh : Fin64 nh) (fnl : Fin64 nl)
    (fdh : Fin64 dh) (fdl : Fin64 dl) (hn0 : 1 / 2 ^ 60 ≤ |val nh|) (hn : |val nh| ≤ 2 ^ 20)
    (hd0 : 1 / 2 ^ 110 ≤ |val dh|) (hd : |val dh| ≤ 2 ^ 40) {α β : ℝ}
    (hα : α ≤ 1 / 2 ^ 45) (hβ : β ≤ 1 / 2 ^ 45)
    (hnl : |val nl| ≤ α * |val nh|) (hdl : |val dl| ≤ β * |val dh|) :
    Fin64 (ddDiv nf nh nl dh dl).1 ∧ Fin64 (ddDiv nf nh nl dh dl).2 ∧
      |val (ddDiv nf nh nl dh dl).1 + val (ddDiv nf nh nl dh dl).2 -
        (val nh + val nl) / (val dh + val dl)| ≤
        1 / 2 ^ 85 * |(val nh + val nl) / (val dh + val dl)| ∧
      |val (ddDiv nf nh nl dh dl).2| ≤
        102 / 100 * (1 / 2 ^ 53 + α + β) * |val (ddDiv nf nh nl dh dl).1| := by
  set A := val nh with hAd
  set B := val dh with hBd
  set a := val nl with had
  set b := val dl with hbd
  have hA0 : 0 < |A| := lt_of_lt_of_le (by positivity) hn0
  have hB0 : 0 < |B| := lt_of_lt_of_le (by positivity) hd0
  have hBne : B ≠ 0 := abs_pos.1 hB0
  have α0 : 0 ≤ α := by
    by_contra h; rw [not_le] at h
    have := mul_neg_of_neg_of_pos h hA0
    linarith only [this, hnl, abs_nonneg a]
  have β0 : 0 ≤ β := by
    by_contra h; rw [not_le] at h
    have := mul_neg_of_neg_of_pos h hB0
    linarith only [this, hdl, abs_nonneg b]
  set q := A / B with hqd
  have hqA : |q| * |B| = |A| := by rw [← abs_mul, hqd, div_mul_cancel₀ _ hBne]
  have hq1 : |q| ≤ 2 ^ 130 := by
    rw [hqd, abs_div, div_le_iff₀ hB0]
    refine hn.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd0 (by positivity)))
    norm_num
  have hq0 : 1 / 2 ^ 100 ≤ |q| := by
    rw [hqd, abs_div, le_div_iff₀ hB0]
    refine le_trans ?_ hn0
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    norm_num
  have q0 := abs_nonneg q
  obtain ⟨f1, e1⟩ := fd_q fnh fdh hBne (hq1.trans (by norm_num))
  change Fin64 (nh / dh) at f1
  rw [← hAd, ← hBd, ← hqd] at e1
  set q1 := nh / dh with hq1d
  set Q1 := val q1 with hQ1
  have e1' : |Q1 - q| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * |q| := by
    refine e1.trans ?_
    have h2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 500) * |q| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hq0 (by positivity))
      norm_num
    linarith only [h2]
  have Q1u : |Q1| ≤ 101 / 100 * |q| := by
    have h := fd_abs e1'
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) ≤ 101 / 100 by norm_num) q0
    linarith only [h, this]
  have Q1l : (1 - 1 / 2 ^ 52) * |q| ≤ |Q1| := by
    have := abs_sub_abs_le_abs_sub q Q1
    rw [abs_sub_comm q] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 500) ≤ 1 / 2 ^ 52 by norm_num) q0
    linarith only [this, e1', h2]
  have Q1lo : 1 / 2 ^ 400 ≤ |Q1| := by
    refine le_trans ?_ Q1l
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq0 (by norm_num))
    norm_num
  have Q1hi : |Q1| ≤ 2 ^ 200 := by
    refine Q1u.trans ((mul_le_mul_of_nonneg_left hq1 (by norm_num)).trans ?_)
    norm_num
  -- `R = A - q1·B`
  set R := A - Q1 * B with hRd
  have hR : |R| ≤ 101 / 100 / 2 ^ 53 * |A| := by
    have e : R = (q - Q1) * B := by
      rw [hRd, hqd]; field_simp
    rw [e, abs_mul, abs_sub_comm, ← hqA, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (e1'.trans (mul_le_mul_of_nonneg_right ?_ q0)) hB0.le
    norm_num
  have hQB : |Q1 * B| ≤ 101 / 100 * |A| := by
    rw [abs_mul, ← hqA, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right Q1u hB0.le
  have A0 := hA0.le
  -- `p = q1·dh`, `e`
  have B1 : 1 / 2 ^ 400 ≤ |B| := le_trans (by norm_num) hd0
  have B2 : |B| ≤ 2 ^ 200 := hd.trans (by norm_num)
  have QBbig : |Q1 * B| ≤ 2 ^ 1000 := by
    refine hQB.trans ((mul_le_mul_of_nonneg_left hn (by norm_num)).trans (by norm_num))
  obtain ⟨fp, vp, ep⟩ := op_mul f1 fdh QBbig
  obtain ⟨fe, ve⟩ := fd_tp nf f1 fdh Q1lo Q1hi B1 B2
  set p := q1 * dh with hpd
  set e := pdTP nf q1 dh p with hed
  rw [← hQ1, ← hBd] at ep ve
  set P := val p with hPd
  have hPe : |P - Q1 * B| ≤ (101 / 100 / 2 ^ 53 + 1 / 2 ^ 900) * |A| :=
    fd_rnd ep hQB hn0
  -- `n1 = nh - p`
  have hAP : |A - P| ≤ 3 / 2 ^ 53 * |A| := by
    have h : |A - P| ≤ |R| + |P - Q1 * B| := by
      have := abs_add_le R (-(P - Q1 * B))
      rwa [abs_neg, show R + -(P - Q1 * B) = A - P by rw [hRd]; ring] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (101 : ℝ) / 100 / 2 ^ 53 + (101 / 100 / 2 ^ 53 + 1 / 2 ^ 900) ≤ 3 / 2 ^ 53 by
        norm_num) A0
    linarith only [h, h2, hR, hPe]
  have big : ∀ x : ℝ, x ≤ 2 ^ 40 * |A| → x ≤ 2 ^ 1000 := fun x hx => by
    refine hx.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans (by norm_num))
  have small : ∀ x c : ℝ, x ≤ c * |A| → c ≤ 1 → x ≤ 2 ^ 1000 := fun x c hx hc =>
    big x (hx.trans (mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) A0))
  obtain ⟨f2, v2, e2⟩ := op_sub fnh fp (by
    rw [← hAd, ← hPd]; exact small _ _ hAP (by norm_num))
  rw [← hAd, ← hPd] at e2
  set n1 := nh - p with hn1d
  set N1 := val n1 with hN1
  have d1 : |N1 - (A - P)| ≤ (3 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900) * |A| := fd_rnd e2 hAP hn0
  -- `r = n1 - e`
  have hne : |N1 - val e| ≤ 102 / 100 / 2 ^ 53 * |A| := by
    have h : |N1 - val e| ≤ |R| + |N1 - (A - P)| := by
      have := abs_add_le R (N1 - (A - P))
      rwa [show R + (N1 - (A - P)) = N1 - val e by rw [ve, hRd]; ring] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (101 : ℝ) / 100 / 2 ^ 53 + (3 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900) ≤ 102 / 100 / 2 ^ 53
        by norm_num) A0
    linarith only [h, h2, hR, d1]
  obtain ⟨f3, v3, e3⟩ := op_sub f2 fe (by
    rw [← hN1]; exact small _ _ hne (by norm_num))
  rw [← hN1] at e3
  set r := n1 - e with hrd
  set Rr := val r with hRr
  have dr : |Rr - R| ≤ 1 / 2 ^ 103 * |A| := by
    have h := fd_rnd e3 hne hn0
    have h' : |Rr - R| ≤ |Rr - (N1 - val e)| + |N1 - (A - P)| := by
      have := abs_add_le (Rr - (N1 - val e)) (N1 - (A - P))
      rwa [show Rr - (N1 - val e) + (N1 - (A - P)) = Rr - R by rw [ve, hRd]; ring] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (102 : ℝ) / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900 +
        (3 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900) ≤ 1 / 2 ^ 103 by norm_num) A0
    linarith only [h, h', h2, d1]
  -- `s2 = r + nl`
  have haA : |a| ≤ 1 / 2 ^ 45 * |A| := hnl.trans (mul_le_mul_of_nonneg_right hα A0)
  have hra : |Rr + a| ≤ 101 / 100 / 2 ^ 45 * |A| := by
    have h1 := fd_abs dr
    have h2 := abs_add_le Rr a
    have h3 := mul_le_mul_of_nonneg_right
      (show (101 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 103 + 1 / 2 ^ 45 ≤ 101 / 100 / 2 ^ 45 by
        norm_num) A0
    linarith only [h1, h2, h3, hR, haA]
  obtain ⟨f4, v4, e4⟩ := op_add f3 fnl (by
    rw [← hRr, ← had]; exact small _ _ hra (by norm_num))
  rw [← hRr, ← had] at e4
  set s2 := r + nl with hs2d
  set S2 := val s2 with hS2
  have d4 : |S2 - (Rr + a)| ≤ 1 / 2 ^ 97 * |A| := by
    refine (fd_rnd e4 hra hn0).trans (mul_le_mul_of_nonneg_right ?_ A0); norm_num
  -- `m = q1·dl`
  have hQb : |Q1 * b| ≤ 101 / 100 * β * |A| := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hdl (abs_nonneg Q1)
    have h2 := mul_le_mul_of_nonneg_left hQB β0
    rw [abs_mul] at h2
    have e : |Q1| * (β * |B|) = β * (|Q1| * |B|) := by ring
    have e' : β * (101 / 100 * |A|) = 101 / 100 * β * |A| := by ring
    linarith only [h1, h2, e, e']
  have hQb' : |Q1 * b| ≤ 101 / 100 / 2 ^ 45 * |A| := by
    refine hQb.trans (mul_le_mul_of_nonneg_right ?_ A0)
    linarith only [hβ]
  obtain ⟨f5, v5, e5⟩ := op_mul f1 fdl (by
    rw [← hQ1, ← hbd]; exact small _ _ hQb' (by norm_num))
  rw [← hQ1, ← hbd] at e5
  set m := q1 * dl with hmd
  set M := val m with hM
  have d5 : |M - Q1 * b| ≤ 1 / 2 ^ 97 * |A| := by
    refine (fd_rnd e5 hQb' hn0).trans (mul_le_mul_of_nonneg_right ?_ A0); norm_num
  -- `s = s2 - m`
  set S := R + a - Q1 * b with hSd
  have hS : |S| ≤ (101 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |A| := by
    have h1 := abs_sub (R + a) (Q1 * b)
    have h2 := abs_add_le R a
    have e : (101 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |A| =
        101 / 100 / 2 ^ 53 * |A| + α * |A| + 101 / 100 * β * |A| := by ring
    linarith only [h1, h2, e, hR, hnl, hQb, hSd]
  have hS' : |S| ≤ 1 / 2 ^ 43 * |A| := by
    refine hS.trans (mul_le_mul_of_nonneg_right ?_ A0)
    have : (101 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 45 + 101 / 100 * (1 / 2 ^ 45) ≤ 1 / 2 ^ 43 := by
      norm_num
    linarith only [hα, hβ, this]
  have hsm : |S2 - M - S| ≤ 1 / 2 ^ 95 * |A| := by
    have h1 := abs_add_le (S2 - (Rr + a)) (Rr - R)
    have h2 := abs_sub (S2 - (Rr + a) + (Rr - R)) (M - Q1 * b)
    rw [show S2 - (Rr + a) + (Rr - R) - (M - Q1 * b) = S2 - M - S by rw [hSd]; ring] at h2
    have h3 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 97 + 1 / 2 ^ 103 + 1 / 2 ^ 97 ≤ 1 / 2 ^ 95 by norm_num) A0
    linarith only [h1, h2, h3, d4, dr, d5]
  have hsm' : |S2 - M| ≤ 2 / 2 ^ 43 * |A| := by
    have h1 := fd_abs hsm
    have h2 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 95 ≤ 2 / 2 ^ 43 by norm_num) A0
    linarith only [h1, h2, hS']
  obtain ⟨f6, v6, e6⟩ := op_sub f4 f5 (by
    rw [← hS2, ← hM]; exact small _ _ hsm' (by norm_num))
  rw [← hS2, ← hM] at e6
  set s := s2 - m with hsd
  set Sv := val s with hSv
  have d6 : |Sv - S| ≤ 1 / 2 ^ 93 * |A| := by
    have h := fd_rnd e6 hsm' hn0
    have h' := abs_sub_le Sv (S2 - M) S
    have h2 := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) / 2 ^ 43 / 2 ^ 53 + 1 / 2 ^ 900 + 1 / 2 ^ 95 ≤ 1 / 2 ^ 93 by norm_num) A0
    linarith only [h, h', h2, hsm]
  -- `q2 = s/dh`
  have hSB : |S / B| ≤ (101 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |q| := by
    rw [abs_div, div_le_iff₀ hB0, mul_assoc, hqA]; exact hS
  have hSB' : |S / B| ≤ 1 / 2 ^ 43 * |q| := by
    rw [abs_div, div_le_iff₀ hB0, mul_assoc, hqA]; exact hS'
  have hsB : |Sv / B - S / B| ≤ 1 / 2 ^ 93 * |q| := by
    rw [← sub_div, abs_div, div_le_iff₀ hB0, mul_assoc, hqA]; exact d6
  have hsB' : |Sv / B| ≤ 2 / 2 ^ 43 * |q| := by
    have h1 := fd_abs hsB
    have h2 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 93 ≤ 2 / 2 ^ 43 by norm_num) q0
    linarith only [h1, h2, hSB']
  obtain ⟨f7, e7⟩ := fd_q f6 fdh hBne (by
    rw [← hSv, ← hBd]
    refine hsB'.trans ((mul_le_mul_of_nonneg_left hq1 (by norm_num)).trans (by norm_num)))
  rw [← hSv, ← hBd] at e7
  set q2 := s / dh with hq2d
  set Q2 := val q2 with hQ2
  have d7 : |Q2 - S / B| ≤ 1 / 2 ^ 92 * |q| := by
    have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * |q| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hq0 (by positivity))
      norm_num
    have h2 := mul_le_mul_of_nonneg_left hsB' (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 := abs_sub_le Q2 (Sv / B) (S / B)
    have h4 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 53 * (2 / 2 ^ 43) + 1 / 2 ^ 500 + 1 / 2 ^ 93 ≤ 1 / 2 ^ 92 by
        norm_num) q0
    linarith only [h1, h2, h3, h4, e7, hsB]
  have eq : ddDiv nf nh nl dh dl = (q1, q2) := rfl
  rw [eq]
  refine ⟨f1, f7, ?_, ?_⟩
  · show |Q1 + Q2 - (A + a) / (B + b)| ≤ 1 / 2 ^ 85 * |(A + a) / (B + b)|
    have hbB : |b| ≤ 1 / 2 ^ 45 * |B| := hdl.trans (mul_le_mul_of_nonneg_right hβ hB0.le)
    have hBb : (1 - 1 / 2 ^ 45) * |B| ≤ |B + b| := by
      have := abs_sub_abs_le_abs_sub B (-b)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, hbB]
    have hBb0 : 0 < |B + b| := lt_of_lt_of_le (mul_pos (by norm_num) hB0) hBb
    have hBbne : B + b ≠ 0 := abs_pos.1 hBb0
    set Q := (A + a) / (B + b) with hQd
    have eQ : Q1 + S / B - Q = b / (B + b) * (S / B) := by
      rw [hSd, hRd, hQd]; field_simp; ring
    have hbb : |b / (B + b)| ≤ 1 / 2 ^ 44 := by
      rw [abs_div, div_le_iff₀ hBb0]
      refine hbB.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hBb (by positivity)))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hB0.le
    have h1 : |Q1 + S / B - Q| ≤ 1 / 2 ^ 87 * |q| := by
      rw [eQ, abs_mul]
      refine (mul_le_mul hbb hSB' (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    have h2 : |q| ≤ 101 / 100 * |Q| := by
      have e : Q * (B + b) = A + a := div_mul_cancel₀ _ hBbne
      have h3 : (1 - 1 / 2 ^ 45) * |A| ≤ |A + a| := by
        have := abs_sub_abs_le_abs_sub A (-a)
        rw [abs_neg, sub_neg_eq_add] at this
        linarith only [this, haA]
      have h4 : |A + a| ≤ |Q| * ((1 + 1 / 2 ^ 45) * |B|) := by
        rw [← e, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith only [abs_add_le B b, hbB]
      have h5 : (1 - 1 / 2 ^ 45) * |q| * |B| ≤ (1 + 1 / 2 ^ 45) * |Q| * |B| := by
        have e1 : (1 - 1 / 2 ^ 45) * |q| * |B| = (1 - 1 / 2 ^ 45) * |A| := by
          rw [mul_assoc, hqA]
        have e2 : (1 + 1 / 2 ^ 45) * |Q| * |B| = |Q| * ((1 + 1 / 2 ^ 45) * |B|) := by ring
        linarith only [e1, e2, h3, h4]
      have h6 := le_of_mul_le_mul_right h5 hB0
      have h7 := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) + 1 / 2 ^ 45 ≤ (1 - 1 / 2 ^ 45) * (101 / 100) by norm_num) (abs_nonneg Q)
      have h8 : (1 - 1 / 2 ^ 45) * |q| ≤ (1 - 1 / 2 ^ 45) * (101 / 100 * |Q|) := by
        rw [← mul_assoc (1 - 1 / 2 ^ 45 : ℝ)]; exact h6.trans h7
      exact le_of_mul_le_mul_left h8 (by norm_num)
    have h9 := abs_add_le (Q2 - S / B) (Q1 + S / B - Q)
    rw [show Q2 - S / B + (Q1 + S / B - Q) = Q1 + Q2 - Q by ring] at h9
    have h10 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ 1 / 2 ^ 92 + 1 / 2 ^ 87 by positivity)
    have h11 := mul_le_mul_of_nonneg_right
      (show ((1 : ℝ) / 2 ^ 92 + 1 / 2 ^ 87) * (101 / 100) ≤ 1 / 2 ^ 85 by norm_num) (abs_nonneg Q)
    have e : (1 / 2 ^ 92 + 1 / 2 ^ 87) * |q| = 1 / 2 ^ 92 * |q| + 1 / 2 ^ 87 * |q| := by ring
    have e' : (1 / 2 ^ 92 + 1 / 2 ^ 87) * (101 / 100 * |Q|) =
        (1 / 2 ^ 92 + 1 / 2 ^ 87) * (101 / 100) * |Q| := by ring
    linarith only [h9, h10, h11, e, e', h1, d7]
  · show |Q2| ≤ 102 / 100 * (1 / 2 ^ 53 + α + β) * |Q1|
    have h1 := fd_abs d7
    have h2 : |Q2| ≤ (101 / 100 / 2 ^ 53 + α + 101 / 100 * β + 1 / 2 ^ 92) * |q| := by
      have e : (101 / 100 / 2 ^ 53 + α + 101 / 100 * β + 1 / 2 ^ 92) * |q| =
          (101 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |q| + 1 / 2 ^ 92 * |q| := by ring
      linarith only [h1, hSB, e]
    have h3 : 101 / 100 / 2 ^ 53 + α + 101 / 100 * β + 1 / 2 ^ 92 ≤
        102 / 100 * (1 / 2 ^ 53 + α + β) * (1 - 1 / 2 ^ 52) := by
      have c1 : (101 : ℝ) / 100 ≤ 102 / 100 * (1 - 1 / 2 ^ 52) := by norm_num
      have c2 : (101 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 92 ≤
          102 / 100 * (1 - 1 / 2 ^ 52) / 2 ^ 53 := by norm_num
      have c3 := mul_le_mul_of_nonneg_right
        ((show (1 : ℝ) ≤ 101 / 100 by norm_num).trans c1) α0
      have c4 := mul_le_mul_of_nonneg_right c1 β0
      have e : 102 / 100 * (1 / 2 ^ 53 + α + β) * (1 - 1 / 2 ^ 52) =
          102 / 100 * (1 - 1 / 2 ^ 52) / 2 ^ 53 + 102 / 100 * (1 - 1 / 2 ^ 52) * α +
            102 / 100 * (1 - 1 / 2 ^ 52) * β := by ring
      linarith only [c2, c3, c4, e]
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 q0).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left Q1l (by positivity)

/-- The quotient of two approximations. -/
theorem fd_ratio {N N' D D' e₁ e₂ : ℝ} (hD : D ≠ 0) (hN : |N' - N| ≤ e₁ * |N|)
    (hD' : |D' - D| ≤ e₂ * |D|) (he₁ : 0 ≤ e₁) (he₂ : e₂ ≤ 1 / 2) :
    |N' / D' - N / D| ≤ 2 * (e₁ + e₂) * |N / D| := by
  have hD0 : 0 < |D| := abs_pos.2 hD
  have e20 : 0 ≤ e₂ := by
    by_contra h; rw [not_le] at h
    have := mul_neg_of_neg_of_pos h hD0
    linarith only [this, hD', abs_nonneg (D' - D)]
  have hD1 : |D| / 2 ≤ |D'| := by
    have h1 := abs_sub_abs_le_abs_sub D D'
    rw [abs_sub_comm] at h1
    have h2 := mul_le_mul_of_nonneg_right he₂ hD0.le
    linarith only [h1, h2, hD']
  have hD'0 : 0 < |D'| := lt_of_lt_of_le (by positivity) hD1
  have hD'ne : D' ≠ 0 := abs_pos.1 hD'0
  have e : N' / D' - N / D = ((N' - N) * D - N * (D' - D)) / (D' * D) := by
    field_simp; ring
  rw [e, abs_div, abs_mul D', div_le_iff₀ (mul_pos hD'0 hD0), abs_div N D]
  have a1 := abs_sub ((N' - N) * D) (N * (D' - D))
  rw [abs_mul, abs_mul] at a1
  have a2 := mul_le_mul_of_nonneg_right hN hD0.le
  have a3 := mul_le_mul_of_nonneg_left hD' (abs_nonneg N)
  have a4 : 2 * (e₁ + e₂) * (|N| / |D|) * (|D'| * |D|) =
      (e₁ + e₂) * |N| * (2 * |D'|) := by field_simp
  have a5 := mul_le_mul_of_nonneg_left (show |D| ≤ 2 * |D'| by linarith only [hD1])
    (show 0 ≤ (e₁ + e₂) * |N| from mul_nonneg (add_nonneg he₁ e20) (abs_nonneg _))
  have a6 : (e₁ + e₂) * |N| * |D| = e₁ * |N| * |D| + |N| * (e₂ * |D|) := by ring
  linarith only [a1, a2, a3, a4, a5, a6]

end Mathri.Tgamma
