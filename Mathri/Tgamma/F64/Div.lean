/-
The double-double quotient of the binary64 `tgamma` kernel (`ddDiv`): for `N = nh + nl` and
`D = dh + dl` with low parts below `2^-45` of the high ones, `q1 = RN(nh/dh)`, its remainder
`nh - q1·dh` from TwoProduct, and `q2 = RN((r + nl - q1·dl)/dh)`: `q1 + q2` within `2^-84·|N/D|`
of `N/D` (`tg_div`).
-/
module

public import Mathri.Tgamma.F64.DD
import Mathri.Tgamma.F64.DivAlg

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The double-double quotient `(nh + nl)/(dh + dl)`, unevaluated. -/
def ddDiv (nf : Bool) (nh nl dh dl : Binary64) : Binary64 × Binary64 :=
  let q1 := nh / dh
  let p := q1 * dh
  let e := pdTP nf q1 dh p
  let r := (nh - p) - e
  let s := (r + nl) - q1 * dl
  (q1, s / dh)


private theorem big1023 : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num

/-- **The double-double quotient**: `q1 + q2` within `2^-84·|N/D|` of `N/D`, `|q2| ≤ 2^-40·|q1|`. -/
theorem tg_div (nf : Bool) {nh nl dh dl : Binary64} (fnh : Fin64 nh) (fnl : Fin64 nl)
    (fdh : Fin64 dh) (fdl : Fin64 dl) (hn0 : 1 / 2 ^ 60 ≤ |val nh|) (hn : |val nh| ≤ 2 ^ 20)
    (hd0 : 1 / 2 ^ 60 ≤ |val dh|) (hd : |val dh| ≤ 2 ^ 40)
    (hq0 : 1 / 2 ^ 59 ≤ |val nh / val dh|) (hq : |val nh / val dh| ≤ 2 ^ 62)
    (hnl : |val nl| ≤ 1 / 2 ^ 45 * |val nh|) (hdl : |val dl| ≤ 1 / 2 ^ 45 * |val dh|) :
    Fin64 (ddDiv nf nh nl dh dl).1 ∧ Fin64 (ddDiv nf nh nl dh dl).2 ∧
      |val (ddDiv nf nh nl dh dl).1 + val (ddDiv nf nh nl dh dl).2 -
        (val nh + val nl) / (val dh + val dl)| ≤
        1 / 2 ^ 84 * |(val nh + val nl) / (val dh + val dl)| := by
  have hb := big1023
  set A := val nh
  set B := val dh
  have hB0 : 0 < |B| := lt_of_lt_of_le (by norm_num) hd0
  have hBne : B ≠ 0 := abs_pos.1 hB0
  -- `q1`
  have fq : Fin64 (nh / dh) := div_fin fnh fdh hBne (hq.trans (by linarith only [hb]))
  have vq := div_val fdh fq
  have eq1 := rerr (A / B)
  rw [← vq] at eq1
  set Q1 := val (nh / dh)
  have hQ1 : |Q1| ≤ 2 ^ 63 := by have := abs_le_of_sub eq1; linarith only [this, hq]
  have hQ10 : 1 / 2 ^ 60 ≤ |Q1| := by
    have := abs_sub_abs_le_abs_sub (A / B) Q1
    rw [abs_sub_comm] at this; linarith only [this, eq1, hq0]
  have h1 : |Q1 * B - A| ≤ 1 / 2 ^ 53 * |A| + 1 / 2 ^ 900 := by
    have e : Q1 * B - A = (Q1 - A / B) * B := by field_simp
    rw [e, abs_mul]
    have := mul_le_mul_of_nonneg_right eq1 hB0.le
    have e2 : (1 / 2 ^ 53 * |A / B| + 1 / 2 ^ 1000) * |B| = 1 / 2 ^ 53 * |A| + |B| / 2 ^ 1000 := by
      have hBa : |B| ≠ 0 := hB0.ne'
      rw [abs_div]; field_simp
    have e3 : |B| / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by
      rw [div_le_iff₀ (by norm_num)]; have : (2 : ℝ) ^ 40 ≤ 1 / 2 ^ 900 * 2 ^ 1000 := by norm_num
      linarith only [hd, this]
    linarith only [this, e2, e3]
  -- `p`, `e`
  obtain ⟨fp, fe, ve⟩ := tg_tp nf fq fdh (le_trans (by norm_num) hQ10) (hQ1.trans (by norm_num))
    (le_trans (by norm_num) hd0) (hd.trans (by norm_num))
  have vp := mul_val fp
  have ep := rerr (Q1 * B)
  rw [← vp] at ep
  set P := val (nh / dh * dh)
  have hQB : |Q1 * B| ≤ 2 ^ 21 := by have := abs_le_of_sub h1; linarith only [this, hn]
  have hP : |P| ≤ 2 ^ 22 := by have := abs_le_of_sub ep; linarith only [this, hQB]
  set E := val (pdTP nf (nh / dh) dh (nh / dh * dh))
  have hE : E = Q1 * B - P := ve
  have hEb : |E| ≤ 1 := by rw [hE, abs_sub_comm]; linarith only [ep, hQB]
  -- `r`
  have ft1 : Fin64 (nh - nh / dh * dh) := sub_fin fnh fp (by
    have := abs_sub A P; linarith only [this, hn, hP, hb])
  have et1 := rerr (A - P)
  rw [← sub_val ft1] at et1
  set T1 := val (nh - nh / dh * dh)
  have hT1 : |T1| ≤ 2 ^ 24 := by
    have := abs_le_of_sub et1; have := abs_sub A P; linarith only [this, ‹|T1| ≤ _›, hn, hP]
  have fr : Fin64 (nh - nh / dh * dh - pdTP nf (nh / dh) dh (nh / dh * dh)) := sub_fin ft1 fe (by
    have := abs_sub T1 E; linarith only [this, hT1, hEb, hb])
  have er := rerr (T1 - E)
  rw [← sub_val fr] at er
  set R := val (nh - nh / dh * dh - pdTP nf (nh / dh) dh (nh / dh * dh))
  have hR : |R| ≤ 2 ^ 26 := by
    have := abs_le_of_sub er; have := abs_sub T1 E; linarith only [this, ‹|R| ≤ _›, hT1, hEb]
  -- `s`
  have hnlb : |val nl| ≤ 1 := by linarith only [hnl, hn]
  have fu : Fin64 (nh - nh / dh * dh - pdTP nf (nh / dh) dh (nh / dh * dh) + nl) := add_fin fr fnl (by
    have := abs_add_le R (val nl); linarith only [this, hR, hnlb, hb])
  have eu := rerr (R + val nl)
  rw [← add_val fu] at eu
  set U := val (nh - nh / dh * dh - pdTP nf (nh / dh) dh (nh / dh * dh) + nl)
  have hU : |U| ≤ 2 ^ 28 := by
    have := abs_le_of_sub eu; have := abs_add_le R (val nl); linarith only [this, ‹|U| ≤ _›, hR, hnlb]
  have hQb : |Q1 * val dl| ≤ 1 / 2 ^ 45 * |Q1 * B| := by
    have := mul_le_mul_of_nonneg_left hdl (abs_nonneg Q1)
    rw [abs_mul, abs_mul]; linarith only [this]
  have fw : Fin64 (nh / dh * dl) := mul_fin fq fdl (by linarith only [hQb, hQB, hb])
  have ew := rerr (Q1 * val dl)
  rw [← mul_val fw] at ew
  set W := val (nh / dh * dl)
  have hW : |W| ≤ 2 := by have := abs_le_of_sub ew; linarith only [this, hQb, hQB]
  have fs : Fin64 (nh - nh / dh * dh - pdTP nf (nh / dh) dh (nh / dh * dh) + nl - nh / dh * dl) :=
    sub_fin fu fw (by have := abs_sub U W; linarith only [this, hU, hW, hb])
  have es := rerr (U - W)
  rw [← sub_val fs] at es
  set S := val (nh - nh / dh * dh - pdTP nf (nh / dh) dh (nh / dh * dh) + nl - nh / dh * dl)
  obtain ⟨hS1, hS2⟩ := div_rem hn0 h1 hE ep et1 er eu ew es hnl hQb
  -- `q2`
  have hSB : |S / B| ≤ 2 ^ 20 := by
    have e : |S / B| ≤ 1 / 2 ^ 42 * |A / B| := by
      rw [abs_div, abs_div, mul_div_assoc']; exact div_le_div_of_nonneg_right hS2 hB0.le
    linarith only [e, hq]
  have fq2 : Fin64 ((nh - nh / dh * dh - pdTP nf (nh / dh) dh (nh / dh * dh) + nl - nh / dh * dl) / dh) :=
    div_fin fs fdh hBne (hSB.trans (by linarith only [hb]))
  have eq2 := rerr (S / B)
  rw [← div_val fdh fq2] at eq2
  refine ⟨fq, fq2, ?_⟩
  exact div_alg hB0 hq0 hdl hnl hS1 hS2 eq2

end Mathri.Tgamma
