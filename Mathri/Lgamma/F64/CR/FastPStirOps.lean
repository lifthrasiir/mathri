/-
The operations of the scaled Stirling path (`lgFastBig`, `2^52 ≤ x`): `TwoProd`, the product
`(log x - 1)·x`, `-log x/2`, the constant and the sums, at the scale `u = x·2^-520`.
-/
module

public import Mathri.Erf.F32.Poly
public import Mathri.Lgamma.F64.CR.AccConsts
public import Mathri.Lgamma.F64.CR.FastPCheck
public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.FastLn
import Mathri.F64.Interval
import Mathri.F64.EFT
import Mathri.F64.Ovf
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

theorem two52 : Fin64 (fw 0x4330000000000000) ∧ val (fw 0x4330000000000000) = 2 ^ 52 := by
  have := of_decodes (w := 0x4330000000000000) (q := 2 ^ 52) (by decide +kernel)
  exact ⟨this.1, by rw [fw, this.2]; norm_num⟩

theorem const_ok :
    isFinW 0x1f70000000000000 = true ∧ dq 0x1f70000000000000 = 1 / 2 ^ 520 ∧
      isFinW 0x6070000000000000 = true ∧ dq 0x6070000000000000 = 2 ^ 520 ∧
      isFinW 0x9f60000000000000 = true ∧ dq 0x9f60000000000000 = -(1 / 2 ^ 521) ∧
      isFinW 0xbff0000000000000 = true ∧ dq 0xbff0000000000000 = -1 ∧
      isFinW (fc.getD 7 0) = true ∧ isFinW (fc.getD 8 0) = true ∧
      |dq (fc.getD 7 0) + dq (fc.getD 8 0) - (hl2piW : ℚ) / 2 ^ 192|
        ≤ 1 / 2 ^ 20 ∧ |dq (fc.getD 7 0)| ≤ 1 ∧ |dq (fc.getD 8 0)| ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem word_val {w : ℕ} (h : isFinW w = true) :
    Fin64 (fw w) ∧ val (fw w) = (dq w : ℝ) := of_decodes (decodes_dq h)

/-- `TwoProd`'s low part, both ways. -/
theorem big_tp (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ))
    (hab : |val a * val b| ≤ 2 ^ (900 : ℤ)) :
    Fin64 (a * b) ∧ val (a * b) = Model.roundAt fmt (val a * val b) ∧
      Fin64 (pdTP nf a b (a * b)) ∧
      |val (pdTP nf a b (a * b)) - (val a * val b - val (a * b))| ≤
        |val a * val b| / 2 ^ 105 + 1 / 2 ^ 999 := by
  have h1000 : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num)
      (by norm_num)
  have e9 : (2 : ℝ) ^ (900 : ℤ) = 2 ^ (900 : ℕ) := by norm_num
  have n9 : (2 : ℝ) ^ (900 : ℕ) ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hab' : |val a * val b| ≤ 2 ^ 1000 := hab.trans (by rw [e9]; exact n9)
  obtain ⟨f, v, er⟩ := op_mul fa fb hab'
  cases nf
  · have nn := val_neg f
    have hz : val a * val b + val (-(a * b)) = val a * val b - val (a * b) := by rw [nn]; ring
    have d : |val a * val b - val (a * b)| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 1000 := by
      rw [abs_sub_comm]; exact er
    have small : |val a * val b - val (a * b)| ≤ 2 ^ (1023 : ℤ) := by
      have m := mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
      have n : (1 : ℝ) / 2 ^ 53 * 2 ^ (900 : ℤ) + 1 / 2 ^ 1000 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [d, m, n]
    have ff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) :=
      fma_fin fa fb (neg_fin f) (by rw [hz]; exact small)
    refine ⟨f, v, ff, ?_⟩
    show |val (ExecFloat.Binary.fma a b (-(a * b))) - _| ≤ _
    rw [fma_val ff, hz]
    refine (rerr _).trans ?_
    have m := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
    have e : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 53 * |val a * val b|) ≤ |val a * val b| / 2 ^ 105 := by
      have : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 53 * |val a * val b|) =
          |val a * val b| / 2 ^ 106 := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    rw [mul_add] at m
    linarith only [m, n, e]
  · obtain ⟨-, f2, v2⟩ := dkP_spec fa fb ha0 ha1 hb0 hb1 (hab.trans h1000)
    refine ⟨f, v, f2, ?_⟩
    change |val (dkP a b (a * b)) - _| ≤ _
    rw [v2, sub_self, abs_zero]
    positivity

theorem floors {u : ℝ} (ulo : 1 / 2 ^ 468 ≤ u) :
    0 < u ∧ 1 / 2 ^ 1000 ≤ u / 2 ^ 500 ∧ 1 / 2 ^ 990 ≤ u / 2 ^ 500 := by
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) ulo
  have fl : (1 : ℝ) / 2 ^ 990 ≤ u / 2 ^ 500 := by
    have h := div_le_div_of_nonneg_right ulo (show (0 : ℝ) ≤ 2 ^ 500 by positivity)
    have e : (1 : ℝ) / 2 ^ 468 / 2 ^ 500 = 1 / 2 ^ 968 := by rw [div_div, ← pow_add]
    rw [e] at h
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) h
  exact ⟨u0, le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) fl, fl⟩

/-- The product `(log x - 1)·x·2^-520`. -/
theorem big_mul (nf : Bool) {u : ℝ} (ulo : 1 / 2 ^ 468 ≤ u) (uhi : u ≤ 2 ^ 495)
    {lm : Binary64 × Binary64} {s : Binary64} (g1 : Fin64 lm.1) (g2 : Fin64 lm.2)
    (fX : Fin64 s) (vX : val s = u) (lm1 : 34 ≤ val lm.1 ∧ val lm.1 ≤ 706)
    (g4' : |val lm.2| ≤ 1 / 2 ^ 41) :
    Fin64 (ddMulD nf lm s).1 ∧ Fin64 (ddMulD nf lm s).2 ∧
      |val (ddMulD nf lm s).1 + val (ddMulD nf lm s).2 - (val lm.1 + val lm.2) * u| ≤
        u / 2 ^ 88 ∧ |val (ddMulD nf lm s).2| ≤ u / 2 ^ 41 ∧
      |val (ddMulD nf lm s).1| ≤ 708 * u := by
  obtain ⟨u0, uf, fl⟩ := floors ulo
  have za : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by rw [zpow_neg, one_div]; norm_num
  have zb : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_num
  have zc : (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 := by norm_num
  have tiny34 : (1 : ℝ) / 2 ^ 484 ≤ 34 := by
    refine le_trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))) (by norm_num)
  have l1a : |val lm.1| = val lm.1 := abs_of_nonneg (by linarith only [lm1.1])
  have sa : |val s| = u := by rw [vX, abs_of_pos u0]
  have uu : |val lm.1 * val s| ≤ 706 * u := by
    rw [abs_mul, l1a, sa]; exact mul_le_mul_of_nonneg_right lm1.2 u0.le
  have u706 : 706 * u ≤ 2 ^ 505 := by
    have m := mul_le_mul (show (706 : ℝ) ≤ 2 ^ 10 by norm_num) uhi u0.le (by positivity)
    rwa [← pow_add] at m
  have p505 : (2 : ℝ) ^ 505 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, vp, ft, et⟩ := big_tp nf g1 fX
    (by rw [za, l1a]; exact tiny34.trans lm1.1)
    (by rw [zb, l1a]; exact lm1.2.trans (le_trans (by norm_num)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 10 ≤ 500))))
    (by
      rw [za, sa]
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) ulo)
    (by rw [zb, sa]; exact uhi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [zc]; exact uu.trans (u706.trans p505))
  set p := lm.1 * s with hp
  set tp := pdTP nf lm.1 s p with htp
  -- the floors are below `u`
  have fl : (1 : ℝ) / 2 ^ 990 ≤ u / 2 ^ 500 := by
    have h := div_le_div_of_nonneg_right ulo (show (0 : ℝ) ≤ 2 ^ 500 by positivity)
    have e : (1 : ℝ) / 2 ^ 468 / 2 ^ 500 = 1 / 2 ^ 968 := by rw [div_div, ← pow_add]
    rw [e] at h
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) h
  have pv : |val p| ≤ 707 * u := by
    have h : |val p - val lm.1 * val s| ≤ 1 / 2 ^ 53 * |val lm.1 * val s| + 1 / 2 ^ 1000 := by
      rw [vp]
      have h := Mathri.F64.rerr (val lm.1 * val s)
      exact h
    have a := abs_le_of_sub h
    have m := mul_le_mul_of_nonneg_left uu (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have q : u / 2 ^ 500 ≤ u / 2 := div_le_div_of_nonneg_left u0.le (by norm_num)
      (le_of_eq_of_le (pow_one (2 : ℝ)).symm (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have c : (1 : ℝ) / 2 ^ 53 * 706 ≤ 1 / 2 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [a, uu, m, t, fl, q, c']
  have tpv : |val tp| ≤ u / 2 ^ 43 := by
    have h : |val p - val lm.1 * val s| ≤ 1 / 2 ^ 53 * |val lm.1 * val s| + 1 / 2 ^ 1000 := by
      rw [vp]; exact Mathri.F64.rerr _
    have a := abs_le_of_sub et
    have b : |val lm.1 * val s - val p| ≤ 1 / 2 ^ 53 * (706 * u) + 1 / 2 ^ 1000 := by
      rw [abs_sub_comm]
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left uu (by positivity)) le_rfl)
    have m := div_le_div_of_nonneg_right uu (show (0 : ℝ) ≤ 2 ^ 105 by positivity)
    have t : (1 : ℝ) / 2 ^ 999 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 990 := by norm_num
    have c : (706 : ℝ) / 2 ^ 105 + 1 / 2 ^ 53 * 706 + 1 / 2 ^ 500 ≤ 1 / 2 ^ 43 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [a, b, m, t, fl, c']
  have l2u : |val lm.2 * val s| ≤ u / 2 ^ 41 := by
    rw [abs_mul, sa]
    exact (mul_le_mul_of_nonneg_right g4' u0.le).trans (le_of_eq (by ring))
  have u41 : u / 2 ^ 41 ≤ 2 ^ 900 := by
    refine le_trans (div_le_self u0.le (one_le_pow₀ (by norm_num))) (uhi.trans ?_)
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tp900 : |val tp| ≤ 2 ^ 900 := by
    refine tpv.trans (le_trans (div_le_self u0.le (one_le_pow₀ (by norm_num))) (uhi.trans ?_))
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fm, em⟩ := op_ma nf g2 fX ft (l2u.trans u41) tp900
  set ma := pdMA nf lm.2 s tp with hma
  have mav : |val ma| ≤ u / 2 ^ 39 ∧ |val ma - (val lm.2 * val s + val tp)| ≤ u / 2 ^ 90 := by
    have e1 : |val ma - (val lm.2 * val s + val tp)| ≤ u / 2 ^ 90 := by
      refine em.trans ?_
      have m := mul_le_mul_of_nonneg_left (add_le_add l2u tpv)
        (show (0 : ℝ) ≤ 3 / 2 ^ 53 by positivity)
      have t : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 990 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have c : (3 : ℝ) / 2 ^ 53 * (1 / 2 ^ 41 + 1 / 2 ^ 43) + 1 / 2 ^ 500 ≤ 1 / 2 ^ 90 := by
        norm_num
      have c' := mul_le_mul_of_nonneg_right c u0.le
      linarith only [m, t, fl, c']
    refine ⟨?_, e1⟩
    have a := abs_le_of_sub e1
    have b := abs_add_le (val lm.2 * val s) (val tp)
    have c : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 43 + 1 / 2 ^ 90 ≤ 1 / 2 ^ 39 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [a, b, l2u, tpv, c']
  have p900 : |val p| ≤ 2 ^ 900 := by
    have m := mul_le_mul (show (707 : ℝ) ≤ 2 ^ 10 by norm_num) uhi u0.le (by positivity)
    rw [← pow_add] at m
    exact pv.trans (m.trans p505)
  have ma900 : |val ma| ≤ 2 ^ 900 := by
    refine mav.1.trans (le_trans (div_le_self u0.le (one_le_pow₀ (by norm_num))) (uhi.trans ?_))
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨a1f, a2f, a1v, ae, a2b⟩ := f2s_err fp fm p900 ma900
  set a := f2s p ma with haa
  have ea : ddMulD nf lm s = a := rfl
  have a1' : |val a.1 + val a.2 - (val lm.1 + val lm.2) * u| ≤ u / 2 ^ 88 := by
    have h1 : |val p + val ma - (val lm.1 + val lm.2) * u| ≤ u / 2 ^ 89 := by
      have e : val p + val ma - (val lm.1 + val lm.2) * u =
          (val ma - (val lm.2 * val s + val tp)) +
            (val tp - (val lm.1 * val s - val p)) := by rw [vX]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add mav.2 et).trans ?_)
      have m := div_le_div_of_nonneg_right uu (show (0 : ℝ) ≤ 2 ^ 105 by positivity)
      have t : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 990 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have c : (1 : ℝ) / 2 ^ 90 + 706 / 2 ^ 105 + 1 / 2 ^ 500 ≤ 1 / 2 ^ 89 := by norm_num
      have c' := mul_le_mul_of_nonneg_right c u0.le
      linarith only [m, t, fl, c']
    have h2 : |val a.1 + val a.2 - (val p + val ma)| ≤ u / 2 ^ 89 := by
      refine ae.trans ?_
      have m := mul_le_mul_of_nonneg_left mav.1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      have n := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add pv mav.1))
        (show (0 : ℝ) ≤ 1 / 2 ^ 104 by positivity)
      have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 39) + 1 / 2 ^ 104 * (707 + 1 / 2 ^ 39) +
          1 / 2 ^ 500 ≤ 1 / 2 ^ 89 := by norm_num
      have c' := mul_le_mul_of_nonneg_right c u0.le
      linarith only [m, n, fl, c']
    have t := abs_sub_le (val a.1 + val a.2) (val p + val ma) ((val lm.1 + val lm.2) * u)
    have e : u / 2 ^ 89 + u / 2 ^ 89 = u / 2 ^ 88 := by ring
    linarith only [t, h1, h2, e]
  have a2' : |val a.2| ≤ u / 2 ^ 41 := by
    refine a2b.trans ?_
    have n := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add pv mav.1))
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have m := mul_le_mul_of_nonneg_left mav.1 (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have c : (1 : ℝ) / 2 ^ 52 * (707 + 1 / 2 ^ 39) + 1 / 2 ^ 51 * (1 / 2 ^ 39) + 1 / 2 ^ 500 ≤
        1 / 2 ^ 41 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [m, n, fl, c']
  have a1b : |val a.1| ≤ 708 * u := by
    have h : |val a.1| ≤ |val a.1 + val a.2| + |val a.2| := by
      have := abs_sub (val a.1 + val a.2) (val a.2)
      rwa [add_sub_cancel_right] at this
    have q := abs_le_of_sub a1'
    have r : |(val lm.1 + val lm.2) * u| ≤ (706 + 1 / 2 ^ 41) * u := by
      rw [abs_mul, abs_of_pos u0]
      refine mul_le_mul_of_nonneg_right ?_ u0.le
      exact (abs_add_le _ _).trans (add_le_add (by rw [l1a]; exact lm1.2) g4')
    have c : (706 : ℝ) + 1 / 2 ^ 41 + 1 / 2 ^ 88 + 1 / 2 ^ 41 ≤ 708 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [h, q, r, a2', c']
  exact ⟨a1f, a2f, a1', a2', a1b⟩

/-- `-log x/2·2^-520`. -/
theorem big_half {u : ℝ} (ulo : 1 / 2 ^ 468 ≤ u) {lx : Binary64 × Binary64}
    (f1 : Fin64 lx.1) (f2 : Fin64 lx.2) (hl2 : |val lx.2| ≤ 1 / 2 ^ 40)
    (Ab : 35 ≤ val lx.1 ∧ val lx.1 ≤ 705) :
    let hh : Binary64 := fw 0x9f60000000000000
    Fin64 (lx.1 * hh) ∧ Fin64 (lx.2 * hh) ∧ |val (lx.1 * hh)| ≤ u / 2 ^ 42 ∧
      |val (lx.2 * hh)| ≤ u / 2 ^ 90 ∧
      |val (lx.1 * hh) + val (lx.2 * hh) - (-(val lx.1 + val lx.2) / 2) / 2 ^ 520| ≤
        u / 2 ^ 90 ∧ (1 : ℝ) / 2 ^ 521 ≤ u / 2 ^ 52 := by
  intro _
  obtain ⟨u0, uf, fl⟩ := floors ulo
  obtain ⟨-, -, -, -, c3, d3, -⟩ := const_ok
  set A := val lx.1 with hA
  set α := val lx.2 with hα
  have Aa : |A| = A := abs_of_nonneg (by linarith only [Ab.1])
  have hw := word_val c3
  have hv : val (fw 0x9f60000000000000) = -(1 / 2 ^ 521) := by rw [hw.2, d3]; push_cast; ring
  set hh := fw 0x9f60000000000000 with hhh
  have half : (1 : ℝ) / 2 ^ 521 ≤ u / 2 ^ 52 := by
    have h := div_le_div_of_nonneg_right ulo (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    have e : (1 : ℝ) / 2 ^ 468 / 2 ^ 52 = 1 / 2 ^ 520 := by rw [div_div, ← pow_add]
    rw [e] at h
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) h
  have h521 : (0 : ℝ) ≤ 1 / 2 ^ 521 := by positivity
  have small521 : (1 : ℝ) / 2 ^ 521 ≤ 1 := by
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hb1 : |val lx.1 * val hh| ≤ 705 * (1 / 2 ^ 521) := by
    rw [abs_mul, hv, abs_neg, abs_of_nonneg h521, ← hA, Aa]
    exact mul_le_mul_of_nonneg_right Ab.2 h521
  have hb2 : |val lx.2 * val hh| ≤ 1 / 2 ^ 40 * (1 / 2 ^ 521) := by
    rw [abs_mul, hv, abs_neg, abs_of_nonneg h521, ← hα]
    exact mul_le_mul_of_nonneg_right hl2 h521
  have k1000 : ∀ q : ℝ, q ≤ 708 → q ≤ 2 ^ 1000 := fun q h => h.trans (le_trans (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 10 ≤ 1000)))
  obtain ⟨b1f, -, b1e⟩ := op_mul f1 hw.1 (hb1.trans (k1000 _ (by
    exact (mul_le_mul_of_nonneg_left small521 (by norm_num)).trans (by norm_num))))
  obtain ⟨b2f, -, b2e⟩ := op_mul f2 hw.1 (hb2.trans (k1000 _ (by
    exact (mul_le_mul_of_nonneg_left small521 (by positivity)).trans (by norm_num))))
  set b1 := lx.1 * hh with hbb1
  set b2 := lx.2 * hh with hbb2
  have uf : (1 : ℝ) / 2 ^ 1000 ≤ u / 2 ^ 500 :=
    le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) fl
  have b1v : |val b1| ≤ u / 2 ^ 42 := by
    have a' := abs_le_of_sub b1e
    have m := mul_le_mul_of_nonneg_left hb1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have h := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ 706 by norm_num)
    have c : (706 : ℝ) / 2 ^ 52 + 1 / 2 ^ 500 ≤ 1 / 2 ^ 42 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    have n0 : (705 : ℝ) * (1 / 2 ^ 521) * (1 + 1 / 2 ^ 53) ≤ 706 * (1 / 2 ^ 521) := by
      have k : (705 : ℝ) * (1 + 1 / 2 ^ 53) ≤ 706 := by norm_num
      have k' := mul_le_mul_of_nonneg_right k h521
      linarith only [k']
    linarith only [a', hb1, m, h, c', n0, uf]
  have b2v : |val b2| ≤ u / 2 ^ 90 := by
    have a' := abs_le_of_sub b2e
    have m := mul_le_mul_of_nonneg_left hb2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have h := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ 1 / 2 ^ 39 by positivity)
    have c : (1 : ℝ) / 2 ^ 39 / 2 ^ 52 + 1 / 2 ^ 500 ≤ 1 / 2 ^ 90 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    have n0 : (1 : ℝ) / 2 ^ 44 * (1 / 2 ^ 521) * (1 + 1 / 2 ^ 53) ≤
        1 / 2 ^ 39 * (1 / 2 ^ 521) := by
      have k : (1 : ℝ) / 2 ^ 40 * (1 + 1 / 2 ^ 53) ≤ 1 / 2 ^ 39 := by norm_num
      have k' := mul_le_mul_of_nonneg_right k h521
      linarith only [k']
    linarith only [a', hb2, m, h, c', n0, uf]
  have b12 : |val b1 + val b2 - (-(A + α) / 2) / 2 ^ 520| ≤ u / 2 ^ 90 := by
    have e : (-(A + α) / 2) / 2 ^ 520 = val lx.1 * val hh + val lx.2 * val hh := by
      rw [hv, ← hA, ← hα, show (2 : ℝ) ^ 521 = 2 ^ 520 * 2 by rw [pow_succ]]
      field_simp
      ring
    rw [e, show val b1 + val b2 - (val lx.1 * val hh + val lx.2 * val hh) =
      (val b1 - val lx.1 * val hh) + (val b2 - val lx.2 * val hh) by ring]
    refine (abs_add_le _ _).trans ((add_le_add b1e b2e).trans ?_)
    have m := mul_le_mul_of_nonneg_left hb1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n := mul_le_mul_of_nonneg_left hb2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have h := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ 706 / 2 ^ 53 by positivity)
    have n0 : (1 : ℝ) / 2 ^ 53 * (705 * (1 / 2 ^ 521)) +
        1 / 2 ^ 53 * (1 / 2 ^ 40 * (1 / 2 ^ 521)) ≤ 706 / 2 ^ 53 * (1 / 2 ^ 521) := by
      have k : (1 : ℝ) / 2 ^ 53 * 705 + 1 / 2 ^ 53 * (1 / 2 ^ 40) ≤ 706 / 2 ^ 53 := by norm_num
      have k' := mul_le_mul_of_nonneg_right k h521
      linarith only [k']
    have c : (706 : ℝ) / 2 ^ 53 / 2 ^ 52 + 2 / 2 ^ 500 ≤ 1 / 2 ^ 90 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [m, n, h, n0, c', uf]
  exact ⟨b1f, b2f, b1v, b2v, b12, half⟩

/-- A constant times `2^-520`. -/
theorem big_cm {u : ℝ} (ulo : 1 / 2 ^ 468 ≤ u) (f : Binary64) (ff : Fin64 f)
    (fb : |val f| ≤ 1) :
    Fin64 (f * fw 0x1f70000000000000) ∧
      |val (f * fw 0x1f70000000000000) - val f * (1 / 2 ^ 520)| ≤ u / 2 ^ 100 ∧
      |val (f * fw 0x1f70000000000000)| ≤ u / 2 ^ 50 ∧ (1 : ℝ) / 2 ^ 520 ≤ u / 2 ^ 52 := by
  obtain ⟨u0, uf, fl⟩ := floors ulo
  obtain ⟨c1, d1, -⟩ := const_ok
  have sw := word_val c1
  have sv : val (fw 0x1f70000000000000) = 1 / 2 ^ 520 := by rw [sw.2, d1]; push_cast; rfl
  set S0 := fw 0x1f70000000000000 with hS0
  have h520 : (0 : ℝ) ≤ 1 / 2 ^ 520 := by positivity
  have s520 : (1 : ℝ) / 2 ^ 520 ≤ u / 2 ^ 52 := by
    have h := div_le_div_of_nonneg_right ulo (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    have e : (1 : ℝ) / 2 ^ 468 / 2 ^ 52 = 1 / 2 ^ 520 := by rw [div_div, ← pow_add]
    rwa [e] at h
  have hb : |val f * val S0| ≤ 1 / 2 ^ 520 := by
    rw [sv, abs_mul, abs_of_nonneg h520]
    exact mul_le_of_le_one_left h520 fb
  obtain ⟨g, -, e⟩ := op_mul ff sw.1 (hb.trans (le_trans
    ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))))
  have m := mul_le_mul_of_nonneg_left (hb.trans s520) (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  have c : (1 : ℝ) / 2 ^ 53 / 2 ^ 52 + 1 / 2 ^ 500 ≤ 1 / 2 ^ 100 := by norm_num
  have c' := mul_le_mul_of_nonneg_right c u0.le
  have e1 : |val (f * S0) - val f * (1 / 2 ^ 520)| ≤ u / 2 ^ 100 := by
    rw [← sv]
    refine e.trans ?_
    linarith only [m, c', uf]
  refine ⟨g, e1, ?_, s520⟩
  have a' := abs_le_of_sub e1
  have q : |val f * (1 / 2 ^ 520)| ≤ u / 2 ^ 52 := by
    rw [← sv]; exact hb.trans s520
  have c2 : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 50 := by norm_num
  have c2' := mul_le_mul_of_nonneg_right c2 u0.le
  linarith only [a', q, c2']

/-- The sum of two double-doubles at the scale `u` of the big path. -/
theorem big_add {u : ℝ} (ulo : 1 / 2 ^ 468 ≤ u) (uhi : u ≤ 2 ^ 495)
    (y z : Binary64 × Binary64) (y1 : Fin64 y.1) (y2 : Fin64 y.2) (z1 : Fin64 z.1)
    (z2 : Fin64 z.2) (hy1 : |val y.1| ≤ 709 * u) (hy2 : |val y.2| ≤ u / 2 ^ 40)
    (hz1 : |val z.1| ≤ u / 2 ^ 40) (hz2 : |val z.2| ≤ u / 2 ^ 80) :
    Fin64 (ddAdd y z).1 ∧ Fin64 (ddAdd y z).2 ∧
      |val (ddAdd y z).1 + val (ddAdd y z).2 - (val y.1 + val y.2 + (val z.1 + val z.2))| ≤
        u / 2 ^ 87 ∧ |val (ddAdd y z).2| ≤ u / 2 ^ 40 ∧
      |val (ddAdd y z).1| ≤ |val y.1 + val y.2 + (val z.1 + val z.2)| + u / 2 ^ 39 ∧
      ∃ v : ℝ, val (ddAdd y z).1 = Model.roundAt fmt v ∧
        |v - (val y.1 + val y.2 + (val z.1 + val z.2))| ≤ u / 2 ^ 86 := by
  obtain ⟨u0, uf, fl⟩ := floors ulo
  have p505 : (2 : ℝ) ^ 505 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have u900 : 709 * u ≤ 2 ^ 900 := by
    have m := mul_le_mul (show (709 : ℝ) ≤ 2 ^ 10 by norm_num) uhi u0.le (by positivity)
    rw [← pow_add] at m
    exact m.trans p505
  have le709 : ∀ q : ℝ, q ≤ 709 * u → q ≤ 2 ^ 900 := fun q h => h.trans u900
  have small : ∀ k : ℕ, u / 2 ^ k ≤ 709 * u := fun k =>
    le_trans (div_le_self u0.le (one_le_pow₀ (by norm_num)))
      (le_mul_of_one_le_left u0.le (by norm_num))
  obtain ⟨s1f, s2f, s1v, sse⟩ := t2s_spec y1 z1 (le709 _ hy1) (le709 _ (hz1.trans (small _)))
  set q := t2s y.1 z.1 with hq
  have s1b : |val q.1| ≤ 710 * u := by
    rw [s1v]
    have h := Mathri.F64.rerr (val y.1 + val z.1)
    have a' := abs_le_of_sub h
    have b := (abs_add_le _ _).trans (add_le_add hy1 hz1)
    have m := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have c : (709 : ℝ) + 1 / 2 ^ 40 + 1 / 2 ^ 53 * (709 + 1 / 2 ^ 40) + 1 / 2 ^ 500 ≤ 710 := by
      norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [a', b, m, c', uf]
  have s2b : |val q.2| ≤ u / 2 ^ 43 := by
    have e : val q.2 = -(val q.1 - (val y.1 + val z.1)) := by linarith only [sse]
    rw [e, abs_neg, s1v]
    refine (Mathri.F64.rerr _).trans ?_
    have b := (abs_add_le _ _).trans (add_le_add hy1 hz1)
    have m := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have c : (1 : ℝ) / 2 ^ 53 * (709 + 1 / 2 ^ 40) + 1 / 2 ^ 500 ≤ 1 / 2 ^ 43 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [m, c', uf]
  have w0 := (abs_add_le (val y.2) (val z.2)).trans (add_le_add hy2 hz2)
  have u40 : u / 2 ^ 40 + u / 2 ^ 80 ≤ 2 ^ 900 :=
    le709 _ (by
      have c : (1 : ℝ) / 2 ^ 40 + 1 / 2 ^ 80 ≤ 709 := by norm_num
      have c' := mul_le_mul_of_nonneg_right c u0.le
      linarith only [c'])
  obtain ⟨w1f, -, w1e⟩ := op_add y2 z2 (w0.trans (u40.trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  set w := y.2 + z.2 with hwd
  have wb : |val w| ≤ u / 2 ^ 39 ∧ |val w - (val y.2 + val z.2)| ≤ u / 2 ^ 92 := by
    have m := mul_le_mul_of_nonneg_left w0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have c : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 40 + 1 / 2 ^ 80) + 1 / 2 ^ 500 ≤ 1 / 2 ^ 92 := by
      norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    have e1 : |val w - (val y.2 + val z.2)| ≤ u / 2 ^ 92 := by
      refine w1e.trans ?_
      linarith only [m, c', uf]
    refine ⟨?_, e1⟩
    have a' := abs_le_of_sub e1
    have d : (1 : ℝ) / 2 ^ 40 + 1 / 2 ^ 80 + 1 / 2 ^ 92 ≤ 1 / 2 ^ 39 := by norm_num
    have d' := mul_le_mul_of_nonneg_right d u0.le
    linarith only [a', w0, d']
  have s2w := (abs_add_le (val q.2) (val w)).trans (add_le_add s2b wb.1)
  have kk : u / 2 ^ 43 + u / 2 ^ 39 ≤ u / 2 ^ 38 := by
    have c : (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 39 ≤ 1 / 2 ^ 38 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [c']
  obtain ⟨t1f, -, t1e⟩ := op_add s2f w1f (s2w.trans (kk.trans (le709 _ (small _) |>.trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
  set t := q.2 + w with htd
  have tb : |val t| ≤ u / 2 ^ 37 ∧ |val t - (val q.2 + val w)| ≤ u / 2 ^ 89 := by
    have m := mul_le_mul_of_nonneg_left (s2w.trans kk)
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have c : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 38) + 1 / 2 ^ 500 ≤ 1 / 2 ^ 89 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    have e1 : |val t - (val q.2 + val w)| ≤ u / 2 ^ 89 := by
      refine t1e.trans ?_
      linarith only [m, c', uf]
    refine ⟨?_, e1⟩
    have a' := abs_le_of_sub e1
    have d : (1 : ℝ) / 2 ^ 38 + 1 / 2 ^ 89 ≤ 1 / 2 ^ 37 := by norm_num
    have d' := mul_le_mul_of_nonneg_right d u0.le
    linarith only [a', s2w, kk, d']
  have s1900 : |val q.1| ≤ 2 ^ 900 := by
    have m := mul_le_mul (show (710 : ℝ) ≤ 2 ^ 10 by norm_num) uhi u0.le (by positivity)
    rw [← pow_add] at m
    exact s1b.trans (m.trans p505)
  obtain ⟨r1f, r2f, r1v, re, r2b⟩ := f2s_err s1f t1f s1900
    (tb.1.trans (le709 _ (small _)))
  have er : ddAdd y z = f2s q.1 t := rfl
  rw [er]
  have s1t := (abs_add_le (val q.1) (val t)).trans (add_le_add s1b tb.1)
  have r12 : |val (f2s q.1 t).1 + val (f2s q.1 t).2 - (val q.1 + val t)| ≤ u / 2 ^ 88 := by
    refine re.trans ?_
    have m := mul_le_mul_of_nonneg_left tb.1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n := mul_le_mul_of_nonneg_left s1t (show (0 : ℝ) ≤ 1 / 2 ^ 104 by positivity)
    have c : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 37) + 1 / 2 ^ 104 * (710 + 1 / 2 ^ 37) + 1 / 2 ^ 500 ≤
        1 / 2 ^ 88 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [m, n, c', fl]
  have tot : |val (f2s q.1 t).1 + val (f2s q.1 t).2 - (val y.1 + val y.2 + (val z.1 + val z.2))| ≤
      u / 2 ^ 87 := by
    have e : val (f2s q.1 t).1 + val (f2s q.1 t).2 - (val y.1 + val y.2 + (val z.1 + val z.2)) =
        (val (f2s q.1 t).1 + val (f2s q.1 t).2 - (val q.1 + val t)) +
          (val t - (val q.2 + val w)) + (val w - (val y.2 + val z.2)) := by
      linear_combination (1 : ℝ) * sse
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add r12 tb.2)) wb.2).trans ?_)
    have c : (1 : ℝ) / 2 ^ 88 + 1 / 2 ^ 89 + 1 / 2 ^ 92 ≤ 1 / 2 ^ 87 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [c']
  have r2 : |val (f2s q.1 t).2| ≤ u / 2 ^ 40 := by
    refine r2b.trans ?_
    have m := mul_le_mul_of_nonneg_left s1t (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n := mul_le_mul_of_nonneg_left tb.1 (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have c : (1 : ℝ) / 2 ^ 52 * (710 + 1 / 2 ^ 37) + 1 / 2 ^ 51 * (1 / 2 ^ 37) + 1 / 2 ^ 500 ≤
        1 / 2 ^ 40 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [m, n, c', fl]
  refine ⟨r1f, r2f, tot, r2, ?_, ⟨val q.1 + val t, r1v, ?_⟩⟩
  swap
  · have e : val q.1 + val t - (val y.1 + val y.2 + (val z.1 + val z.2)) =
        (val t - (val q.2 + val w)) + (val w - (val y.2 + val z.2)) := by
      linear_combination (1 : ℝ) * sse
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add tb.2 wb.2).trans ?_)
    have c : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 92 ≤ 1 / 2 ^ 86 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [c']
  have h : |val (f2s q.1 t).1| ≤ |val (f2s q.1 t).1 + val (f2s q.1 t).2| + |val (f2s q.1 t).2| := by
    have := abs_sub (val (f2s q.1 t).1 + val (f2s q.1 t).2) (val (f2s q.1 t).2)
    rwa [add_sub_cancel_right] at this
  have g := abs_le_of_sub tot
  have c : (1 : ℝ) / 2 ^ 87 + 1 / 2 ^ 40 ≤ 1 / 2 ^ 39 := by norm_num
  have c' := mul_le_mul_of_nonneg_right c u0.le
  linarith only [h, g, r2, c']

end Mathri.Lgamma
