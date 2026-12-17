/-
**The polynomial path of the binary64 `expm1`** on `2^-54 ≤ |x| < 1/16` (`emPolyP_spec`): the
roundings of `Mathri.Expm1.emPolyP`, one by one, feed `Mathri.Expm1.em_poly_core`.
-/
module

public import Mathri.Expm1.F64.Poly
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `s - x` is exact, and `x2h - (s - x)` is the error of `s = RN(x + x2h)`. -/
theorem emPoly_fs {x x2h : Binary64} (hx : Fin64 x) (f2 : Fin64 x2h) {a : ℝ} (ha : |val x| = a)
    (ha0 : 1 / 2 ^ 54 ≤ a) (ha1 : a ≤ 1 / 16) (hP : |val x2h| ≤ a / 30) :
    Fin64 (x + x2h) ∧ Fin64 (x2h - (x + x2h - x)) ∧
      val (x2h - (x + x2h - x)) = val x + val x2h - val (x + x2h) ∧
      |val (x2h - (x + x2h - x))| ≤ a * (17 / 16) / 2 ^ 53 + 1 / 2 ^ 200 := by
  have hpos : 0 ≤ a := ha ▸ abs_nonneg _
  have ax : |val x| ≤ 1 / 16 := by rw [ha]; exact ha1
  have aP : |val x2h| ≤ 1 / 16 := by linarith only [hP, ha1]
  obtain ⟨fs, es, -⟩ := rn_add hx f2 ax aP (by norm_num)
  have hz : |val x + val x2h| ≤ a * (17 / 16) := by
    refine (abs_add_le _ _).trans ?_; rw [ha]; linarith only [hP, hpos]
  have es' := rnb es hz
  have bs := abs_le.1 es'
  -- Sterbenz
  set S := val (x + x2h)
  have hSX : |S - val x| ≤ a / 16 := by
    have : |S - val x| ≤ |S - (val x + val x2h)| + |val x2h| := by
      have := abs_add_le (S - (val x + val x2h)) (val x2h)
      rwa [show S - (val x + val x2h) + val x2h = S - val x by ring] at this
    have h200 : 1 / 2 ^ 200 ≤ a / 1000 := by linarith only [ha0]
    linarith only [this, es', hP, hpos, h200]
  have hsame : 0 ≤ S * val x := by
    have : S * val x = val x ^ 2 + (S - val x) * val x := by ring
    rw [this]
    have h1 : |(S - val x) * val x| ≤ a / 16 * a := by rw [abs_mul, ha]; exact mul_le_mul_of_nonneg_right hSX hpos
    have h2 : val x ^ 2 = a ^ 2 := by rw [← ha, sq_abs]
    have := (abs_le.1 h1).1
    nlinarith only [this, h2, hpos]
  have hS1 : |S| ≤ 2 * |val x| := by
    have := abs_le_of_sub hSX; rw [ha] at this ⊢; linarith only [this, hpos]
  have hS2 : |val x| ≤ 2 * |S| := by
    have := abs_sub_abs_le_abs_sub (val x) S
    rw [abs_sub_comm] at this; rw [ha] at this ⊢; linarith only [this, hSX, hpos]
  have fd : Fin64 (x + x2h - x) := sub_fin fs hx (le1023 (by
    have := abs_sub S (val x); linarith only [this, hS1, ax, ha]))
  have vd : val (x + x2h - x) = S - val x := by
    rw [sub_val fd]
    exact Model.roundAt_sub_eq_of_sterbenz_of_same_sign fmt ((onGrid_iff _).2 (onGrid_val fs))
      ((onGrid_iff _).2 (onGrid_val hx)) hsame hS1 hS2
  -- the error term
  have hg : OnGrid (val x2h - (S - val x)) := by
    have := add_err_onGrid (onGrid_val hx) (onGrid_val f2)
    rw [← add_val fs] at this
    rwa [show val x + val x2h - S = val x2h - (S - val x) by ring] at this
  have fe : Fin64 (x2h - (x + x2h - x)) := sub_fin f2 fd (le1023 (by
    rw [vd]; have := abs_sub (val x2h) (S - val x); linarith only [this, aP, hSX, ha1]))
  have ve : val (x2h - (x + x2h - x)) = val x + val x2h - S := by
    rw [sub_exact fe (by rw [vd]; exact hg), vd]; ring
  refine ⟨fs, fe, ve, ?_⟩
  rw [ve, abs_sub_comm]; exact es'

/-- `δ`, the error bound of the polynomial path. -/
noncomputable def emPolyD (a : ℝ) : ℝ := a ^ 3 * (3 / 2) / 2 ^ 53 + a * (3 / 2) / 2 ^ 106 + 1 / 2 ^ 190

set_option maxHeartbeats 1000000 in
/-- **The polynomial path** on `2^-54 ≤ |x| < 1/16`. -/
theorem emPolyP_spec {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 54 ≤ |val x|)
    (ha1 : |val x| < 1 / 16) :
    Fin64 (emPolyP hor lo x).1 ∧ Fin64 (emPolyP hor lo x).2.1 ∧ Fin64 (emPolyP hor lo x).2.2 ∧
      |val (emPolyP hor lo x).1 + val (emPolyP hor lo x).2.1 - (Real.exp (val x) - 1)| ≤
        emPolyD |val x| ∧
      emPolyD |val x| + (|val (emPolyP hor lo x).2.1| + val (emPolyP hor lo x).2.2) / 2 ^ 53 +
        1 / 2 ^ 200 ≤ val (emPolyP hor lo x).2.2 ∧
      0 ≤ val (emPolyP hor lo x).2.2 ∧ val (emPolyP hor lo x).2.2 ≤ 1 ∧
      |val (emPolyP hor lo x).2.1| ≤ 1 ∧ |val (emPolyP hor lo x).1| ≤ 1 := by
  set a := |val x| with had
  set X := val x with hXd
  clear_value a
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have h2 : a ^ 2 ≤ a / 16 := by nlinarith only [hpos, ha1]
  have h3 : a ^ 3 ≤ a ^ 2 / 16 := by nlinarith only [hpos, ha1, sq_nonneg a]
  have h2' : a / 2 ^ 54 ≤ a ^ 2 := by nlinarith only [hpos, ha0]
  have h3' : a ^ 2 / 2 ^ 54 ≤ a ^ 3 := by nlinarith only [hpos, ha0, sq_nonneg a]
  have hX2 : X ^ 2 = a ^ 2 := by rw [had, sq_abs]
  have ha2 : 1 / 2 ^ 108 ≤ a ^ 2 := by linarith only [h2', ha0]
  have ha3 : 1 / 2 ^ 162 ≤ a ^ 3 := by linarith only [h3', ha2]
  -- `hx = x/2`
  obtain ⟨fH, vH⟩ := wHalfE_spec
  have e1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  obtain ⟨fh, vh⟩ := mul_pow2 hx fH vH (m1022 (by rw [← had]; linarith only [ha0]))
    (m1022 (by rw [e1, abs_mul, ← had]; norm_num; linarith only [ha0]))
    (le1023 (by rw [e1, abs_mul, ← had]; norm_num; linarith only [ha1]))
  rw [e1] at vh
  set hx' := x * d64 wHalfE
  have ah : |val hx'| = a / 2 := by rw [vh, abs_mul, ← had]; norm_num; ring
  -- `x2h`
  obtain ⟨f2, e2, -⟩ := rn_mul hx fh (le_of_eq had.symm) (le_of_eq ah) (by nlinarith only [ha1, hpos])
  set x2h := x * hx'
  have hz2 : X * val hx' = X ^ 2 / 2 := by rw [vh]; ring
  rw [hz2] at e2
  have e2' := rnb e2 (show |X ^ 2 / 2| ≤ a ^ 2 / 2 by rw [abs_div, abs_two, abs_pow, ← had])
  rw [show a ^ 2 / 2 / 2 ^ 53 = a ^ 2 / 2 ^ 54 by ring] at e2'
  have bP := abs_le.1 e2'
  have hPa : |val x2h| ≤ a / 30 := by
    rw [abs_le]; constructor <;> nlinarith only [bP.1, bP.2, hX2, h2, hpos, ha0]
  -- `x2l`
  obtain ⟨fl, vl⟩ := hL x hx' hx fh (by rw [← had]; linarith only [ha0]) (by rw [← had]; linarith only [ha1])
    (by rw [ah]; linarith only [ha0]) (by rw [ah]; linarith only [ha1])
  rw [hz2] at vl
  -- `s`, `e`
  obtain ⟨fs, fe, ve, be⟩ := emPoly_fs hx f2 had.symm ha0 ha1.le hPa
  -- `M = x·x2h`
  have aP2 : |val x2h| ≤ a ^ 2 * (33 / 64) := by
    rw [abs_le]; constructor <;> nlinarith only [bP.1, bP.2, hX2, h2', hpos, ha0]
  obtain ⟨fM, eM, -⟩ := rn_mul hx f2 (le_of_eq had.symm) aP2 (by nlinarith only [ha1, hpos])
  have hXP : |X * val x2h| ≤ a ^ 3 * (33 / 64) := by
    rw [abs_mul, ← had]; nlinarith only [aP2, hpos]
  have eM' := rnb eM hXP
  have aM : |val (x * x2h)| ≤ a ^ 3 * (33 / 64) + a ^ 3 / 2 ^ 30 := by
    have r1 := abs_le_of_sub eM'
    have r2 : (1 : ℝ) / 2 ^ 200 ≤ a ^ 3 / 2 ^ 38 := by linarith only [ha3]
    linarith only [r1, r2, hXP, ha3]
  -- `q`, `n`
  obtain ⟨fq, eq, bQ⟩ := hH x hx (by rw [← had]; exact ha1.le)
  have aq : |val (hor x)| ≤ 16 / 45 + 3 / 2 ^ 55 := by
    have := abs_le_of_sub eq; linarith only [this, bQ]
  obtain ⟨fn, en, -⟩ := rn_mul fM fq aM aq (by nlinarith only [ha1, hpos, h3, h2])
  have hMq : |val (x * x2h) * val (hor x)| ≤ a ^ 3 * (1 / 5) := by
    rw [abs_mul]
    have := mul_le_mul aM aq (abs_nonneg _) (by positivity)
    nlinarith only [this, sq_nonneg a, hpos]
  have en' := rnb en hMq
  have an : |val (x * x2h * hor x)| ≤ a ^ 3 / 5 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200 := by
    have r1 := abs_le_of_sub en'
    linarith only [r1, hMq, ha3]
  -- `t = x2l + n`
  have aL : |val (lo x hx' x2h)| ≤ a ^ 2 / 2 ^ 54 + 1 / 2 ^ 200 := by
    rw [vl, abs_sub_comm]; exact e2'
  obtain ⟨ft, et, -⟩ := rn_add fl fn aL an (by nlinarith only [ha1, hpos, h3, h2])
  have h200 : (1 : ℝ) / 2 ^ 198 ≤ a ^ 3 / 2 ^ 30 := by linarith only [ha3]
  have hLn : |val (lo x hx' x2h) + val (x * x2h * hor x)| ≤ a ^ 2 / 2 ^ 54 + a ^ 3 * (21 / 100) := by
    refine (abs_add_le _ _).trans ?_; nlinarith only [aL, an, h200, hpos]
  have et1 := rnb et hLn
  have et' : |val (lo x hx' x2h + x * x2h * hor x) - (val (lo x hx' x2h) + val (x * x2h * hor x))| ≤
      (a ^ 2 / 2 ^ 54 + a ^ 3 / 4) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have : (a ^ 2 / 2 ^ 54 + a ^ 3 * (21 / 100)) / 2 ^ 53 ≤ (a ^ 2 / 2 ^ 54 + a ^ 3 / 4) / 2 ^ 53 := by
      have : 0 ≤ a ^ 3 := by positivity
      linarith only [this]
    linarith only [et1, this]
  have at' : |val (lo x hx' x2h + x * x2h * hor x)| ≤ a ^ 2 / 2 ^ 54 + a ^ 3 / 4 := by
    have := abs_le_of_sub et1
    have h30 : 0 ≤ a ^ 3 := by positivity
    nlinarith only [this, hLn, h200, h3', h30]
  -- `l = e + t`
  have ae : |val (x2h - (x + x2h - x))| ≤ a * (17 / 16) / 2 ^ 53 + 1 / 2 ^ 200 := be
  obtain ⟨fL, eL, -⟩ := rn_add fe ft ae at' (by linarith only [ha1, hpos, h3, h2])
  have hEt : |val (x2h - (x + x2h - x)) + val (lo x hx' x2h + x * x2h * hor x)| ≤
      a * (17 / 16) / 2 ^ 53 + a ^ 2 / 2 ^ 54 + a ^ 3 / 4 + 1 / 2 ^ 200 := by
    refine (abs_add_le _ _).trans ?_; linarith only [ae, at']
  have eL1 := rnb eL hEt
  have eL' : |val (x2h - (x + x2h - x) + (lo x hx' x2h + x * x2h * hor x)) -
      (val (x2h - (x + x2h - x)) + val (lo x hx' x2h + x * x2h * hor x))| ≤
      (a * (17 / 16) / 2 ^ 53 + a ^ 2 / 2 ^ 54 + a ^ 3 / 4) / 2 ^ 53 + 1 / 2 ^ 199 := by
    linarith only [eL1]
  -- the width
  obtain ⟨fw, hw1, hw0, hw2⟩ := emPoly_w hx f2 had.symm ha0 ha1.le e2'
  -- Taylor
  have hT := em_taylor (X := X) (by rw [← had]; exact ha1.le)
  rw [show |X| ^ 3 = a ^ 3 by rw [had]] at hT
  obtain ⟨k1, k2, k3⟩ := em_poly_core (X := X) (a := a) (P := val x2h) (L := val (lo x hx' x2h))
    (S := val (x + x2h)) (E := val (x2h - (x + x2h - x))) (M := val (x * x2h)) (q := val (hor x))
    (Q := hR X emTs) (n := val (x * x2h * hor x)) (t := val (lo x hx' x2h + x * x2h * hor x))
    (l := val (x2h - (x + x2h - x) + (lo x hx' x2h + x * x2h * hor x)))
    (w := val (emAbs x * (x2h * d64 wKp + d64 wCw))) (y := Real.exp X - 1)
    had.symm ha0 ha1.le e2' (by rw [vl]) ve be eM' eq bQ en' et' at' eL' hT hw1
  refine ⟨fs, fL, fw, k1, k2, hw0, hw2, k3, ?_⟩
  have r1 := rn_abs (val x + val x2h)
  rw [← add_val fs] at r1
  have r2 := abs_add_le (val x) (val x2h)
  show |val (x + x2h)| ≤ 1
  rw [← had] at r2
  linarith only [r1, r2, hPa, ha1, hpos]

end Mathri.Expm1
