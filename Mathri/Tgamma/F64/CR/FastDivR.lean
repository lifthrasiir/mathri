/-
The quotient of the middle path of the fast binary64 `tgamma` (`|x| < 8.5`, `n ≤ 0`) with one
reciprocal (`ddDivR`): `fd_div`'s bound (`fd_divR`) with a high part `nh·(1/dh)`, which need not
be the rounded quotient. `1/dh` depends on the divisor alone, so it is computed beside the cell.
-/
module

public import Mathri.Tgamma.F64.CR.FastDiv
import Mathri.F64.EFT
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma

set_option exponentiation.threshold 2000

/-- The double-double quotient with one reciprocal: `r = 1/dh`, `q = nh·r`, the residual of
`q` as `ddDiv`'s, and `r` times it. `r` depends on the divisor alone. -/
def ddDivR (nf : Bool) (nh nl dh dl : Binary64) : Binary64 × Binary64 :=
  let r := fw 0x3ff0000000000000 / dh
  let q := nh * r
  let p := q * dh
  let e := pdTP nf q dh p
  (q, (((nh - p) - e) + nl - q * dl) * r)

private theorem fd_one :
    Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  have d : decodes 0x3ff0000000000000 1 = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes d
  push_cast at v
  exact ⟨f, v⟩

/-- A product by the reciprocal `r` of `B`, rounded: within `2^-52·(1 + 1/100)` of `z/B`. -/
private theorem fd_qr {z r B m : ℝ} (hr : |r - 1 / B| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * |1 / B|)
    (hm : |m - z * r| ≤ 1 / 2 ^ 53 * |z * r| + 1 / 2 ^ 1000)
    (hz : 1 / 2 ^ 500 ≤ |z / B|) : |m - z / B| ≤ 201 / 100 / 2 ^ 53 * |z / B| := by
  have h0 := abs_nonneg (z / B)
  have e : z * r - z / B = z * (r - 1 / B) := by ring
  have h1 : |z * r - z / B| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * |z / B| := by
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_left hr (abs_nonneg z)).trans (le_of_eq ?_)
    rw [show z / B = z * (1 / B) by ring, abs_mul z]; ring
  have h2 := fd_abs h1
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have h4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * |z / B| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
    norm_num
  have h5 := abs_sub_le m (z * r) (z / B)
  have h6 := mul_le_mul_of_nonneg_right
    (show 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) +
        1 / 2 ^ 53 * (1 + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500)) + 1 / 2 ^ 500 ≤
        (201 : ℝ) / 100 / 2 ^ 53 by norm_num) h0
  linarith only [h1, hm, h3, h4, h5, h6]

/-- **The quotient with one reciprocal**, for a quotient up to `2^130`: within `2^-85`, relative,
with a low part of at most `(2^-52 + α + β)·|q|`, where `α`, `β` bound the low parts. -/
theorem fd_divR (nf : Bool) {nh nl dh dl : Binary64} (fnh : Fin64 nh) (fnl : Fin64 nl)
    (fdh : Fin64 dh) (fdl : Fin64 dl) (hn0 : 1 / 2 ^ 60 ≤ |val nh|) (hn : |val nh| ≤ 2 ^ 20)
    (hd0 : 1 / 2 ^ 110 ≤ |val dh|) (hd : |val dh| ≤ 2 ^ 40) {α β : ℝ}
    (hα : α ≤ 1 / 2 ^ 45) (hβ : β ≤ 1 / 2 ^ 45)
    (hnl : |val nl| ≤ α * |val nh|) (hdl : |val dl| ≤ β * |val dh|) :
    Fin64 (ddDivR nf nh nl dh dl).1 ∧ Fin64 (ddDivR nf nh nl dh dl).2 ∧
      |val (ddDivR nf nh nl dh dl).1 + val (ddDivR nf nh nl dh dl).2 -
        (val nh + val nl) / (val dh + val dl)| ≤
        1 / 2 ^ 85 * |(val nh + val nl) / (val dh + val dl)| ∧
      |val (ddDivR nf nh nl dh dl).2| ≤
        102 / 100 * (1 / 2 ^ 52 + α + β) * |val (ddDivR nf nh nl dh dl).1| := by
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
  -- `r = 1/dh`
  obtain ⟨fo, vo⟩ := fd_one
  have hiB : |1 / B| ≤ 2 ^ 110 := by
    rw [abs_div, abs_one, div_le_iff₀ hB0]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hd0 (by positivity))
  have hiB0 : 1 / 2 ^ 40 ≤ |1 / B| := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hB0 hd
  obtain ⟨fr, er⟩ := fd_q fo fdh hBne (by
    rw [vo, ← hBd]; exact hiB.trans (by norm_num))
  rw [vo, ← hBd] at er
  set r := fw 0x3ff0000000000000 / dh with hrd'
  set ρ := val r with hρ
  have er' : |ρ - 1 / B| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * |1 / B| := by
    refine er.trans ?_
    have h2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 500) * |1 / B| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hiB0 (by positivity))
      norm_num
    linarith only [h2]
  have hρu : |ρ| ≤ 2 ^ 111 := by
    have h := fd_abs er'
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 500) ≤ 1 by norm_num) (abs_nonneg (1 / B))
    have e : (2 : ℝ) ^ 111 = 2 ^ 110 + 2 ^ 110 := by norm_num
    linarith only [h, this, hiB, e]
  -- `q1 = nh·r`
  have hAρ : |A * ρ| ≤ 2 ^ 131 := by
    rw [abs_mul]
    exact (mul_le_mul hn hρu (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨f1, v1, e1⟩ := op_mul fnh fr (by rw [← hAd, ← hρ]; exact hAρ.trans (by norm_num))
  rw [← hAd, ← hρ] at e1
  set q1 := nh * r with hq1d
  set Q1 := val q1 with hQ1
  have e1' : |Q1 - q| ≤ 201 / 100 / 2 ^ 53 * |q| :=
    fd_qr er' e1 (le_trans (by norm_num) hq0)
  have Q1u : |Q1| ≤ 101 / 100 * |q| := by
    have h := fd_abs e1'
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) + 201 / 100 / 2 ^ 53 ≤ 101 / 100 by norm_num) q0
    linarith only [h, this]
  have Q1l : (1 - 1 / 2 ^ 51) * |q| ≤ |Q1| := by
    have := abs_sub_abs_le_abs_sub q Q1
    rw [abs_sub_comm q] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (201 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 2 ^ 51 by norm_num) q0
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
  have hR : |R| ≤ 201 / 100 / 2 ^ 53 * |A| := by
    have e : R = (q - Q1) * B := by
      rw [hRd, hqd]; field_simp
    rw [e, abs_mul, abs_sub_comm, ← hqA, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right e1' hB0.le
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
  have hAP : |A - P| ≤ 4 / 2 ^ 53 * |A| := by
    have h : |A - P| ≤ |R| + |P - Q1 * B| := by
      have := abs_add_le R (-(P - Q1 * B))
      rwa [abs_neg, show R + -(P - Q1 * B) = A - P by rw [hRd]; ring] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (201 : ℝ) / 100 / 2 ^ 53 + (101 / 100 / 2 ^ 53 + 1 / 2 ^ 900) ≤ 4 / 2 ^ 53 by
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
  have d1 : |N1 - (A - P)| ≤ (4 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900) * |A| := fd_rnd e2 hAP hn0
  -- `r = n1 - e`
  have hne : |N1 - val e| ≤ 202 / 100 / 2 ^ 53 * |A| := by
    have h : |N1 - val e| ≤ |R| + |N1 - (A - P)| := by
      have := abs_add_le R (N1 - (A - P))
      rwa [show R + (N1 - (A - P)) = N1 - val e by rw [ve, hRd]; ring] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (201 : ℝ) / 100 / 2 ^ 53 + (4 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900) ≤ 202 / 100 / 2 ^ 53
        by norm_num) A0
    linarith only [h, h2, hR, d1]
  obtain ⟨f3, v3, e3⟩ := op_sub f2 fe (by
    rw [← hN1]; exact small _ _ hne (by norm_num))
  rw [← hN1] at e3
  set w := n1 - e with hwd
  set Rr := val w with hRr
  have dr : |Rr - R| ≤ 1 / 2 ^ 103 * |A| := by
    have h := fd_rnd e3 hne hn0
    have h' : |Rr - R| ≤ |Rr - (N1 - val e)| + |N1 - (A - P)| := by
      have := abs_add_le (Rr - (N1 - val e)) (N1 - (A - P))
      rwa [show Rr - (N1 - val e) + (N1 - (A - P)) = Rr - R by rw [ve, hRd]; ring] at this
    have h2 := mul_le_mul_of_nonneg_right
      (show (202 : ℝ) / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900 +
        (4 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 900) ≤ 1 / 2 ^ 103 by norm_num) A0
    linarith only [h, h', h2, d1]
  -- `s2 = r + nl`
  have haA : |a| ≤ 1 / 2 ^ 45 * |A| := hnl.trans (mul_le_mul_of_nonneg_right hα A0)
  have hra : |Rr + a| ≤ 101 / 100 / 2 ^ 45 * |A| := by
    have h1 := fd_abs dr
    have h2 := abs_add_le Rr a
    have h3 := mul_le_mul_of_nonneg_right
      (show (201 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 103 + 1 / 2 ^ 45 ≤ 101 / 100 / 2 ^ 45 by
        norm_num) A0
    linarith only [h1, h2, h3, hR, haA]
  obtain ⟨f4, v4, e4⟩ := op_add f3 fnl (by
    rw [← hRr, ← had]; exact small _ _ hra (by norm_num))
  rw [← hRr, ← had] at e4
  set s2 := w + nl with hs2d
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
  have hS : |S| ≤ (201 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |A| := by
    have h1 := abs_sub (R + a) (Q1 * b)
    have h2 := abs_add_le R a
    have e : (201 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |A| =
        201 / 100 / 2 ^ 53 * |A| + α * |A| + 101 / 100 * β * |A| := by ring
    linarith only [h1, h2, e, hR, hnl, hQb, hSd]
  have hS' : |S| ≤ 1 / 2 ^ 43 * |A| := by
    refine hS.trans (mul_le_mul_of_nonneg_right ?_ A0)
    have : (201 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 45 + 101 / 100 * (1 / 2 ^ 45) ≤ 1 / 2 ^ 43 := by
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
  -- `q2 = s·r`
  have hSB : |S / B| ≤ (201 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |q| := by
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
  have hsr : |Sv * ρ| ≤ 2 ^ 500 := by
    have h1 : |Sv| ≤ 2 ^ 21 := by
      have h2 := fd_abs d6
      have h3 := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 93 ≤ 1 by norm_num) A0
      have e : (2 : ℝ) ^ 21 = 2 ^ 20 + 2 ^ 20 := by norm_num
      linarith only [h2, h3, hS', hn, e]
    rw [abs_mul]
    exact (mul_le_mul h1 hρu (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨f7, v7, e7⟩ := op_mul f6 fr (by
    rw [← hSv, ← hρ]; exact hsr.trans (by norm_num))
  rw [← hSv, ← hρ] at e7
  set q2 := s * r with hq2d
  set Q2 := val q2 with hQ2
  have d7 : |Q2 - S / B| ≤ 1 / 2 ^ 92 * |q| := by
    have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * |q| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hq0 (by positivity))
      norm_num
    have e : Sv * ρ - Sv / B = Sv * (ρ - 1 / B) := by ring
    have h2 : |Sv * ρ - Sv / B| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * |Sv / B| := by
      rw [e, abs_mul]
      refine (mul_le_mul_of_nonneg_left er' (abs_nonneg Sv)).trans (le_of_eq ?_)
      rw [show Sv / B = Sv * (1 / B) by ring, abs_mul Sv]; ring
    have h3 := fd_abs h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h5 := abs_sub_le Q2 (Sv * ρ) (Sv / B)
    have h6 := abs_sub_le Q2 (Sv / B) (S / B)
    have h7 := mul_le_mul_of_nonneg_left hsB' (show (0 : ℝ) ≤
      1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) +
        1 / 2 ^ 53 * (1 + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500)) by positivity)
    have h8 := mul_le_mul_of_nonneg_right
      (show (1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) +
          1 / 2 ^ 53 * (1 + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500))) * (2 / 2 ^ 43) + 1 / 2 ^ 500 +
          1 / 2 ^ 93 ≤ (1 : ℝ) / 2 ^ 92 by norm_num) q0
    linarith only [h1, h2, h4, h5, h6, h7, h8, e7, hsB]
  have eq : ddDivR nf nh nl dh dl = (q1, q2) := rfl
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
  · show |Q2| ≤ 102 / 100 * (1 / 2 ^ 52 + α + β) * |Q1|
    have h1 := fd_abs d7
    have h2 : |Q2| ≤ (201 / 100 / 2 ^ 53 + α + 101 / 100 * β + 1 / 2 ^ 92) * |q| := by
      have e : (201 / 100 / 2 ^ 53 + α + 101 / 100 * β + 1 / 2 ^ 92) * |q| =
          (201 / 100 / 2 ^ 53 + α + 101 / 100 * β) * |q| + 1 / 2 ^ 92 * |q| := by ring
      linarith only [h1, hSB, e]
    have h3 : 201 / 100 / 2 ^ 53 + α + 101 / 100 * β + 1 / 2 ^ 92 ≤
        102 / 100 * (1 / 2 ^ 52 + α + β) * (1 - 1 / 2 ^ 51) := by
      have c1 : (101 : ℝ) / 100 ≤ 102 / 100 * (1 - 1 / 2 ^ 51) := by norm_num
      have c2 : (201 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 92 ≤
          102 / 100 * (1 - 1 / 2 ^ 51) / 2 ^ 52 := by norm_num
      have c3 := mul_le_mul_of_nonneg_right
        ((show (1 : ℝ) ≤ 101 / 100 by norm_num).trans c1) α0
      have c4 := mul_le_mul_of_nonneg_right c1 β0
      have e : 102 / 100 * (1 / 2 ^ 52 + α + β) * (1 - 1 / 2 ^ 51) =
          102 / 100 * (1 - 1 / 2 ^ 51) / 2 ^ 52 + 102 / 100 * (1 - 1 / 2 ^ 51) * α +
            102 / 100 * (1 - 1 / 2 ^ 51) * β := by ring
      linarith only [c2, c3, c4, e]
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 q0).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left Q1l (by positivity)

end Mathri.Tgamma
