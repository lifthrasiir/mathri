/-
The arm of the binary64 `ctgamma` left of -11 with `|y| < 12` (`rpole_close`): the reflection with the
logarithm of `2^500 sin(πz)` in the exponent.
-/
module

public import Mathri.Complex.Tgamma.F64.Pole
public import Mathri.Log.Spec
import Mathri.Complex.Tgamma.F64.Const
import Mathri.Complex.Tgamma.Trans
import Mathri.Complex.Tgamma.Kappa
import Mathri.F64.Ops
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub CLogSpec64)

set_option exponentiation.threshold 2000

/-- `log(2^500 π) - log M`. -/
private theorem lead {ln : Binary64 → Binary64} (hn : Mathri.Log.LogSpec64CR ln) {M : Binary64}
    (fM : Fin64 M) (h1 : 1 / 2 ^ 600 ≤ val M) (h2 : val M ≤ 2 ^ 600) :
    Fin64 (d64 lsW - ln M) ∧
      |val (d64 lsW - ln M) - (500 * Real.log 2 + Real.log Real.pi - Real.log (val M))| ≤ 1445 * (1 / 2 ^ 53) ∧
      |500 * Real.log 2 + Real.log Real.pi - Real.log (val M)| ≤ 766 := by
  have M0 : 0 < val M := lt_of_lt_of_le (by positivity) h1
  have hs := half_small.2.1
  obtain ⟨f1, e1, l0, l1⟩ := ls_ok
  obtain ⟨f2, e2⟩ := hn.1 M fM M0
  have r := rn_err (Real.log (val M))
  rw [← e2] at r
  have b : |Real.log (val M)| ≤ 416 := by
    have a1 := Real.log_le_log (by positivity) h1
    have a2 := Real.log_le_log M0 h2
    rw [one_div, Real.log_inv, Real.log_pow] at a1
    rw [Real.log_pow] at a2
    push_cast at a1 a2
    rw [abs_le]; constructor <;> linarith only [a1, a2, Real.log_two_lt_d9]
  have b1 := abs_sub_abs_le_abs_sub (val (ln M)) (Real.log (val M))
  have c1 := abs_sub (val (d64 lsW)) (val (ln M))
  rw [abs_of_nonneg l0] at c1
  have c2 : |val (d64 lsW) - val (ln M)| ≤ 765 := by
    norm_num at r hs; linarith only [c1, l1, b1, r, b, hs]
  have f := F64.sub_fin f1 f2 (c2.trans (le_trans (by norm_num)
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (10 : ℤ) ≤ 1023))))
  have r' := rn_err (val (d64 lsW) - val (ln M))
  rw [← F64.sub_val f] at r'
  have t1 := abs_sub_le (val (d64 lsW - ln M)) (val (d64 lsW) - val (ln M))
    (500 * Real.log 2 + Real.log Real.pi - Real.log (val M))
  have t2 := abs_sub (val (d64 lsW) - (500 * Real.log 2 + Real.log Real.pi)) (val (ln M) - Real.log (val M))
  rw [sub_sub_sub_comm] at t2
  have t3 := abs_sub_abs_le_abs_sub (500 * Real.log 2 + Real.log Real.pi - Real.log (val M))
    (val (d64 lsW) - val (ln M))
  rw [abs_sub_comm (500 * Real.log 2 + Real.log Real.pi - Real.log (val M)) (val (d64 lsW) - _)] at t3
  refine ⟨f, ?_, ?_⟩
  · norm_num at e1 r r' hs ⊢; linarith only [t1, t2, e1, r, r', hs, b, c2]
  · norm_num at e1 r hs; linarith only [t3, t2, e1, r, hs, b, c2]

/-- `log(2^500 π) - log M` less a logarithm of the scaled sine. -/
private theorem lead_sub {D : Binary64} {L : Binary64 × Binary64} {t : ℝ} {l : ℂ}
    (hD : Fin64 D ∧ |val D - t| ≤ 1445 * (1 / 2 ^ 53) ∧ |t| ≤ 766) (fL : Fin2 L)
    (hL : ‖c64 L - l‖ ≤ 65 * (1 / 2 ^ 53)) (hl : ‖l‖ ≤ 4) :
    Fin2 (D - L.1, -L.2) ∧ ‖c64 (D - L.1, -L.2) - ((t : ℂ) - l)‖ ≤ 1 / 2 ^ 53 * 3450 ∧ ‖(t : ℂ) - l‖ ≤ 770 := by
  obtain ⟨fD, eD, bD⟩ := hD
  have hs := half_small.2.1
  have k1 := (Complex.abs_re_le_norm (c64 L - l)).trans hL
  have k2 := (Complex.abs_im_le_norm (c64 L - l)).trans hL
  change |val L.1 - l.re| ≤ _ at k1
  change |val L.2 - l.im| ≤ _ at k2
  have b1 := (Complex.abs_re_le_norm l).trans hl
  have t1 := abs_sub (val D - t) (val L.1 - l.re)
  rw [sub_sub_sub_comm] at t1
  have t2 := abs_sub_abs_le_abs_sub (val D - val L.1) (t - l.re)
  have t3 := abs_sub t l.re
  have c : |val D - val L.1| ≤ 771 := by
    norm_num at eD k1; linarith only [t1, t2, t3, eD, k1, bD, b1]
  have f := F64.sub_fin fD fL.1 (c.trans (le_trans (by norm_num)
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (10 : ℤ) ≤ 1023))))
  have r := rn_err (val D - val L.1)
  rw [← F64.sub_val f] at r
  have t4 := abs_sub_le (val (D - L.1)) (val D - val L.1) (t - l.re)
  refine ⟨⟨f, F64.neg_fin fL.2⟩, ?_, ?_⟩
  · refine (norm_parts' (c := 2300 * (1 / 2 ^ 53)) ?_ ?_).trans (le_of_eq (by norm_num))
    · rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re]
      change |val (D - L.1) - (t - l.re)| ≤ _
      norm_num at eD k1 r hs ⊢; linarith only [t1, t4, eD, k1, r, hs, c]
    · rw [Complex.sub_im, Complex.sub_im, Complex.ofReal_im, zero_sub]
      change |val (-L.2) - -l.im| ≤ _
      rw [F64.val_neg fL.2, neg_sub_neg, abs_sub_comm]
      exact k2.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · have := norm_sub_le (t : ℂ) l
    rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith only [this, bD, hl]

/-- The reflection as one exponential. -/
private theorem formula {z s l η G r : ℂ} {M : ℝ} (hM : 0 < M) (hs : s ≠ 0)
    (hsin : s = (2 ^ 500 : ℝ) * Complex.sin (Real.pi * z)) (h : s = (M : ℂ) * Complex.exp (l - η))
    (hg : Complex.Gamma z = Real.pi / (Complex.sin (Real.pi * z) * Complex.exp (G + r))) :
    Complex.Gamma z = Complex.exp (((500 * Real.log 2 + Real.log Real.pi - Real.log M : ℝ) : ℂ) - l - G + (η - r)) := by
  have P5 : ((2 ^ 500 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have M0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have e1 : Complex.exp ((500 * Real.log 2 + Real.log Real.pi - Real.log M : ℝ) : ℂ) =
      ((2 ^ 500 : ℝ) : ℂ) * Real.pi / M := by
    rw [← Complex.ofReal_exp, Real.exp_sub, Real.exp_add, Real.exp_log Real.pi_pos, Real.exp_log hM,
      show 500 * Real.log 2 = Real.log ((2 : ℝ) ^ 500) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    push_cast; ring
  rw [show ((500 * Real.log 2 + Real.log Real.pi - Real.log M : ℝ) : ℂ) - l - G + (η - r) =
    ((500 * Real.log 2 + Real.log Real.pi - Real.log M : ℝ) : ℂ) + (-(l - η) + -(G + r)) by ring,
    Complex.exp_add, Complex.exp_add, e1, Complex.exp_neg, Complex.exp_neg, hg]
  have hs0 : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsin; exact hs hsin
  have x0 := Complex.exp_ne_zero (l - η)
  have g0 := Complex.exp_ne_zero (G + r)
  rw [hsin] at h
  generalize ((2 ^ 500 : ℝ) : ℂ) = T at P5 h ⊢
  generalize Complex.exp (l - η) = X at x0 h ⊢
  field_simp
  linear_combination -h

/-- **Left of -11, near the real axis.** -/
theorem rpole_close {lg ex : Binary64 → Binary64 → Binary64 × Binary64} {ln : Binary64 → Binary64}
    (hl : CLogSpec64 false 1 lg 3) (he : ExpOk ex) (hn : Mathri.Log.LogSpec64CR ln) {x y a b M : Binary64}
    (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : val x ≤ -11) (h2 : |val y| < 12)
    (hp : PoleOk a b M (sinP (c64 (x, y))) (56 / 10 + 44 / 10 * |val y|))
    (hκ : kap (c64 (x, y)) ≤ 2 ^ 40) :
    NClose64 (rpoleF lg ex ln x y a b M) (Complex.Gamma (c64 (x, y))) (2 ^ (8 : ℤ) * (1 + kap (c64 (x, y)))) := by
  have hre : (c64 (x, y)).re = val x := rfl
  have n11 : 11 ≤ ‖c64 (x, y)‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (c64 (x, y)))
    rw [hre, abs_of_nonpos (by linarith only [h1])]; linarith only [h1]
  have k2 := norm_le_11 n11
  change _ ≤ kap _ at k2
  have nz : ‖c64 (x, y)‖ ≤ 2 ^ 39 := by norm_num at hκ ⊢; linarith only [k2, hκ]
  have nx := (Complex.abs_re_le_norm (c64 (x, y))).trans nz
  rw [hre] at nx
  have hx2 : val x ≤ 1 / 2 := by linarith only [h1]
  obtain ⟨aw, aA⟩ := arg_left hx hy hx2 (le_trans (by norm_num) (abs_le.1 nx).1)
  have nw : ‖1 - c64 (x, y)‖ ≤ 2 ^ 40 := by
    have := norm_sub_le 1 (c64 (x, y))
    rw [norm_one] at this; norm_num at nz ⊢; linarith only [this, nz]
  have w12' : 12 ≤ ‖1 - c64 (x, y)‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (1 - c64 (x, y))))
    rw [Complex.sub_re, Complex.one_re, hre]; linarith only [h1]
  have hv : val (-y) ≠ 0 := by rw [F64.val_neg hy]; exact neg_ne_zero.2 h0
  obtain ⟨f, e, g⟩ := expo_large hl aw (nw.trans (by norm_num)) hv aA w12'
  have r1 := reflect_le (z := c64 (x, y)) n11 hx2
  change _ ≤ 19 / 10 * kap _ at r1
  obtain ⟨r, rr, eq⟩ := gamma_reflect_stirling (z := c64 (x, y)) hx2 w12'
  -- the sine
  obtain ⟨q1, q2, q3, q4, q5⟩ := hp.quot
  have M0 : 0 < val M := lt_of_lt_of_le (by positivity) hp.lo
  have S0 : c64 (a / M, b / M) ≠ 0 := by
    intro h; rw [h, norm_zero] at q4; norm_num at q4
  have s0 : sinP (c64 (x, y)) / (val M : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at q2; norm_num at q2
  have lS : ‖Complex.log (c64 (a / M, b / M))‖ ≤ 4 := by
    have a1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (c64 (a / M, b / M)))
    rw [Complex.log_re, Complex.log_im] at a1
    have a2 := Complex.abs_arg_le_pi (c64 (a / M, b / M))
    have p0 : 0 < ‖c64 (a / M, b / M)‖ := norm_pos_iff.2 S0
    have a3 := Real.log_le_sub_one_of_pos p0
    have a4 := Real.one_sub_inv_le_log_of_pos p0
    have a5 : ‖c64 (a / M, b / M)‖⁻¹ ≤ 10 / 9 := by
      rw [inv_le_comm₀ p0 (by norm_num)]; norm_num at q4 ⊢; exact q4
    have a6 : |Real.log ‖c64 (a / M, b / M)‖| ≤ 6 / 10 := by
      rw [abs_le]; constructor <;> linarith only [a3, a4, a5, q5]
    linarith only [a1, a2, a6, Real.pi_lt_d2]
  obtain ⟨l, l1, l2, fL, eL⟩ := log_near_any hl q1.1 S0 (lS.trans (le_trans (by norm_num) big60))
  have hξ : ‖c64 (a / M, b / M) / (sinP (c64 (x, y)) / (val M : ℂ)) - 1‖ ≤ 60 * (1 / 2 ^ 53) := by
    rw [div_sub_one s0, norm_div, div_le_iff₀ (norm_pos_iff.2 s0)]
    refine q1.2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (by linarith only [h2]) (by positivity)
  have hη := log_one_small (hξ.trans (by norm_num))
  rw [add_sub_cancel] at hη
  set η := Complex.log (c64 (a / M, b / M) / (sinP (c64 (x, y)) / (val M : ℂ))) with hηd
  have hs : sinP (c64 (x, y)) = (val M : ℂ) * Complex.exp (l - η) := by
    rw [Complex.exp_sub, l1, hηd, Complex.exp_log (div_ne_zero S0 s0)]
    have := Complex.ofReal_ne_zero.2 M0.ne'
    field_simp
  have s1 : sinP (c64 (x, y)) ≠ 0 := fun h => s0 (by rw [h, zero_div])
  have F := formula M0 s1 rfl hs eq
  have hl4 : ‖l‖ ≤ 4 := l2.trans_le lS
  obtain ⟨fQ, eQ, nQ⟩ := lead_sub (lead hn hp.fM hp.lo hp.hi) fL (eL.trans (by
    have hs := half_small.2.1
    norm_num at hs ⊢; linarith only [hs, hl4])) hl4
  have k0 : 0 ≤ kap (c64 (x, y)) := by unfold kap; positivity
  obtain ⟨F1, E⟩ := sub_final fQ f eQ e (by norm_num) (by norm_num at hκ ⊢; linarith only [r1, hκ])
    (nQ.trans (by norm_num)) (g.trans (by norm_num at hκ ⊢; linarith only [r1, hκ]))
  rw [F]
  refine exp_nclose (T := c64 (_, _)) k0 hκ ?_ (he _ _ F1.1 F1.2)
  have rη := (norm_sub_le η r).trans (add_le_add (hη.trans (mul_le_mul_of_nonneg_left hξ (by norm_num))) rr)
  have d := norm_sub_le_of_le E rη
  rw [sub_sub] at d
  rw [add_assoc ((1 - c64 (x, y) - 1 / 2) * Complex.log (1 - c64 (x, y)) - (1 - c64 (x, y)))]
  refine d.trans ?_
  clear d E eq e eQ F
  generalize ‖(1 - c64 (x, y) - 1 / 2) * Complex.log (1 - c64 (x, y)) - (1 - c64 (x, y)) +
    ((Real.log (2 * Real.pi) / 2 : ℝ) + stirP (1 - c64 (x, y)))‖ = t at *
  generalize ‖1 - c64 (x, y)‖ * ‖Complex.log (1 - c64 (x, y))‖ = l' at *
  generalize ‖((500 * Real.log 2 + Real.log Real.pi - Real.log (val M) : ℝ) : ℂ) - l‖ = q at *
  norm_num
  linarith only [k0, r1, nQ, g, k2, n11]

end Mathri.Complex.Tgamma.F64
