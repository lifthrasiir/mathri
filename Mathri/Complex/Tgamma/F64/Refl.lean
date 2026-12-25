/-
The arm of the binary64 `ctgamma` left of 1/2 and near 0 (`rsmall_close`): the reflection, with
`sin(πz)` over its greater part `M` in the denominator, and `2^500/M` last, where it may overflow.
-/
module

public import Mathri.Complex.Tgamma.F64.Pole
import Mathri.Complex.Tgamma.F64.Small
import Mathri.Complex.Tgamma.F64.Const
import Mathri.Complex.Tgamma.Trans
import Mathri.Complex.Tgamma.Kappa
import Mathri.Complex.Sinh.F64.Last
import Mathri.F64.Ops
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub CLogSpec64)

set_option exponentiation.threshold 2000

/-- One part of `g/M·2^500`. -/
private theorem last_part {g M : Binary64} {γ N e : ℝ} (fg : Fin64 g) (fM : Fin64 M) (m0 : 1 / 2 ^ 600 ≤ val M)
    (hg : |val g| ≤ 2 ^ 401) (hN : N * val M = 2 ^ 500 * e) (h1 : 1 / 2 ^ 400 ≤ N) {k : ℝ}
    (hk' : k ≤ 2 ^ 11) (hγ : |val g - γ| ≤ k * (1 / 2 ^ 53) * e) (hγ' : |γ| ≤ e) :
    Within64 (g / M * d64 wBig) (γ / val M * 2 ^ 500) ((k + 201 / 100) * (1 / 2 ^ 53) * N) := by
  have M0 : 0 < val M := lt_of_lt_of_le (by positivity) m0
  have P : (0 : ℝ) < 2 ^ 500 := by positivity
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) h1
  have hs := half_small.1
  have s0 := half_small.2.2
  have f := F64.div_fin fg fM M0.ne' (by
    rw [abs_div, abs_of_pos M0, div_le_iff₀ M0]
    refine hg.trans (le_trans ?_ (mul_le_mul_of_nonneg_left m0 (by positivity)))
    rw [show (1023 : ℤ) = ((423 + 600 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add, mul_assoc,
      mul_one_div_cancel (by positivity), mul_one]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have r := rn_err (val g / val M)
  rw [← F64.div_val fM f] at r
  -- times `2^500`
  have eN : e / val M * 2 ^ 500 = N := by rw [div_mul_eq_mul_div, mul_comm, ← hN]; field_simp
  have a1 : |val g / val M * 2 ^ 500 - γ / val M * 2 ^ 500| ≤ k * (1 / 2 ^ 53) * N := by
    rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos M0, abs_of_pos P, ← eN]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ M0.le) P.le).trans (le_of_eq ?_)
    ring
  have a2 : |γ / val M * 2 ^ 500| ≤ N := by
    rw [abs_mul, abs_div, abs_of_pos M0, abs_of_pos P, ← eN]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ' M0.le) P.le
  have r' : |val (g / M) * 2 ^ 500 - val g / val M * 2 ^ 500| ≤
      1 / 2 ^ 53 * |val g / val M * 2 ^ 500| + 1 / 2 ^ 99 * N := by
    rw [← sub_mul, abs_mul, abs_mul (val g / val M), abs_of_pos P]
    have h0 : halfSub * 2 ^ 500 ≤ 1 / 2 ^ 99 * N := by
      have h3 := mul_le_mul_of_nonneg_right hs P.le
      have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 99 by positivity)
      refine h3.trans (le_trans ?_ h4)
      rw [show (1000 : ℕ) = 500 + 500 by norm_num, pow_add, ← one_div_mul_one_div, mul_assoc,
        one_div_mul_cancel P.ne', mul_one, one_div_mul_one_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right r P.le, h0]
  have h0' : halfSub ≤ 1 / 2 ^ 99 * N := by
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 99 by positivity)
    refine hs.trans (le_trans ?_ h4)
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize val g / val M * 2 ^ 500 = A at *
  generalize γ / val M * 2 ^ 500 = t at *
  have b1 := abs_sub_abs_le_abs_sub A t
  have b2 := abs_sub_abs_le_abs_sub (val (g / M) * 2 ^ 500) A
  have b3 := abs_sub_le (val (g / M) * 2 ^ 500) A t
  have k1 : k * (1 / 2 ^ 53) * N ≤ 1 / 2 ^ 42 * N :=
    mul_le_mul_of_nonneg_right (by norm_num at hk' ⊢; linarith only [hk']) N0.le
  have c1 : |val (g / M) * 2 ^ 500 - t| ≤ (k + 1001 / 1000) * (1 / 2 ^ 53) * N := by
    norm_num [-abs_mul] at a1 r' k1 ⊢; linarith only [a1, a2, r', b1, b3, k1, N0]
  have c2 : |val (g / M) * 2 ^ 500| ≤ 1001 / 1000 * N := by
    norm_num [-abs_mul] at a1 r' k1 ⊢; linarith only [a1, a2, r', b1, b2, k1, N0]
  have hm := mul_ovf' f big_ok.1
  rw [big_ok.2] at hm
  rcases hm with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · refine .inl ⟨g1, ?_⟩
    have r2 := rn_err (val (g / M) * 2 ^ 500)
    rw [← g2] at r2
    have := abs_sub_le (val (g / M * d64 wBig)) (val (g / M) * 2 ^ 500) t
    norm_num [-abs_mul] at r2 c1 h0' ⊢
    linarith only [this, r2, c1, c2, h0', N0]
  · refine .inr ?_
    rw [g1]
    have c3 : (k + 1001 / 1000) * (1 / 2 ^ 53) * N ≤ (k + 201 / 100) * (1 / 2 ^ 53) * N := by
      norm_num; linarith only [N0]
    obtain ⟨l1, l2⟩ := abs_le.1 (c1.trans c3)
    unfold F64.infOf64
    by_cases hp : val (g / M) * 2 ^ 500 < 0
    · rw [abs_of_neg hp] at g2
      exact .inr ⟨by rw [ite_eq_left hp]; rfl, by linarith only [g2, l1]⟩
    · rw [abs_of_nonneg (not_lt.1 hp)] at g2
      exact .inl ⟨by rw [ite_eq_right hp]; rfl, by linarith only [g2, l2]⟩

private theorem formula {z P V s e : ℂ} {M C : ℝ} (hP : P ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0) (he : e ≠ 0) (hM : M ≠ 0)
    (hC : C ≠ 0) (hsin : s = (2 ^ 500 : ℝ) * Complex.sin (Real.pi * z))
    (h : Complex.Gamma (1 - z) * P = V * C * e) :
    Complex.Gamma z = P * e⁻¹ / (V * (s / (M : ℂ))) * ((Real.pi / C : ℝ) : ℂ) / (M : ℂ) * (2 ^ 500 : ℝ) := by
  have P5 : ((2 ^ 500 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have M0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM
  have C0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC
  have r := Complex.Gamma_mul_Gamma_one_sub z
  have hs0 : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsin; exact hs hsin
  have g : Complex.Gamma (1 - z) = V * C * e / P := by rw [← h]; field_simp
  have g0 : V * C * e / P ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hV C0) he) hP
  rw [g] at r
  rw [← eq_div_iff g0] at r
  rw [r, hsin, Complex.ofReal_div]
  generalize ((2 ^ 500 : ℝ) : ℂ) = T at P5 ⊢
  field_simp

/-- **Left of 1/2, near 0.** -/
theorem rsmall_close {lg ex : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    (he : ExpOk ex) {x y a b M : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : val x ≤ 1 / 2)
    (h2 : |val y| < 12) (h3 : -11 < val x)
    (hp : PoleOk a b M (sinP (c64 (x, y))) (56 / 10 + 44 / 10 * |val y|)) :
    NClose64 (rsmallF lg ex x y a b M) (Complex.Gamma (c64 (x, y))) (2 ^ (8 : ℤ) * (1 + kap (c64 (x, y)))) := by
  obtain ⟨aw, aA⟩ := arg_left hx hy h1 (le_trans (by norm_num) h3.le)
  have wre : (1 - c64 (x, y)).re = 1 - val x := by rw [Complex.sub_re, Complex.one_re]; rfl
  have wim : (1 - c64 (x, y)).im = -val y := by rw [Complex.sub_im, Complex.one_im, zero_sub]; rfl
  have hb : Box (1 - c64 (x, y)) := ⟨aw.half, by rw [wre]; linarith only [h3], by rw [wim, abs_neg]; exact h2.le⟩
  have hv : val (-y) ≠ 0 := by rw [F64.val_neg hy]; exact neg_ne_zero.2 h0
  obtain ⟨r, hr, eq⟩ := gamma_shift aw.half
  obtain ⟨nE, -, e1⟩ := exps_rl hl he aw hb hv aA hr
  obtain ⟨s0, s1⟩ := shiftErr_le hb
  obtain ⟨q1, q2, q3, -, -⟩ := hp.quot
  have r0 := hp.rho
  have M0 : 0 < val M := lt_of_lt_of_le (by positivity) hp.lo
  have p12 := pow12_rl (shift_arg aw hb) (by linarith only [hb.shift.1]) (hb.shift.2.trans (by norm_num))
  have ex150 := exp_mod (t := -(shiftE (1 - c64 (x, y)) + r)) (by rwa [norm_neg])
  -- the numerator
  have P1 := prod_rl aw (hb.norm.trans (by norm_num))
  have pmod := hb.prod_150
  have mn := Mod.of_150 pmod ex150
  have n1 := P1.mul e1 (by norm_num) (by linarith only [s0]) (by norm_num) (by linarith only [s1])
    (pow_mid (a := 400) (b := 400) (by norm_num) (by norm_num) mn.1 mn.2)
    (l := shiftErr (1 - c64 (x, y)) + 1013 / 10) (by linarith only)
  -- the denominator
  have md := Mod.of_150 hb.pow_150 (b := ‖sinP (c64 (x, y)) / (val M : ℂ)‖)
    ⟨le_trans (by norm_num) q2, q3.trans (by norm_num)⟩
  set ρ := 56 / 10 + 44 / 10 * |val y| with hρ
  have d1 := p12.mul q1 (by norm_num) (by linarith only [r0.1]) (by norm_num) (by linarith only [r0.2])
    (pow_mid (a := 400) (b := 400) (by norm_num) (by norm_num) md.1 md.2)
    (l := ρ + 553 / 10) (by linarith only)
  rw [← norm_mul] at mn md
  -- the quotient
  obtain ⟨-, -, c3, c4⟩ := c_ok
  have c0 := c_pos
  have K1 : 1 ≤ Real.pi / shiftC := by
    rw [le_div_iff₀ c0]; linarith only [c4, Real.pi_gt_three]
  have K2 : Real.pi / shiftC ≤ 2 ^ 20 := by
    rw [div_le_iff₀ c0]; norm_num at c3 ⊢; linarith only [c3, Real.pi_lt_d2]
  have g := div_rl n1 d1 (by linarith only [s0]) (by linarith only [r0.1]) (by linarith only [s1])
    (by linarith only [r0.2]) mn md k_ok (le_trans (by norm_num) K1) K2
  have S0 : sinP (c64 (x, y)) ≠ 0 := by
    intro h; rw [h, zero_div, norm_zero] at q2; norm_num at q2
  have F := formula (z := c64 (x, y)) (M := val M) (C := shiftC)
    (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) pmod.1))
    (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hb.pow_60.1)) S0
    (Complex.exp_ne_zero (shiftE (1 - c64 (x, y)) + r)) M0.ne' c0.ne' rfl (by rw [prod12_eq]; exact eq)
  rw [← Complex.exp_neg] at F
  have nG : ‖prod12 (1 - c64 (x, y)) * Complex.exp (-(shiftE (1 - c64 (x, y)) + r)) /
      ((1 - c64 (x, y) + 12) ^ 12 * (sinP (c64 (x, y)) / (val M : ℂ))) * ((Real.pi / shiftC : ℝ) : ℂ)‖ =
      ‖prod12 (1 - c64 (x, y))‖ * ‖Complex.exp (-(shiftE (1 - c64 (x, y)) + r))‖ /
        (‖(1 - c64 (x, y) + 12) ^ 12‖ * ‖sinP (c64 (x, y)) / (val M : ℂ)‖) * (Real.pi / shiftC) := by
    rw [norm_mul, norm_div, norm_mul, norm_mul (_ ^ 12), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans K1)]
  have hlo := hb.prod_12.1
  have hpw := hb.pow_60
  have G1 : 1 / 2 ^ 250 ≤ ‖prod12 (1 - c64 (x, y))‖ * ‖Complex.exp (-(shiftE (1 - c64 (x, y)) + r))‖ /
        (‖(1 - c64 (x, y) + 12) ^ 12‖ * ‖sinP (c64 (x, y)) / (val M : ℂ)‖) * (Real.pi / shiftC) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) K1)
    rw [le_div_iff₀ (by have := hpw.1; positivity)]
    have t1 := mul_le_mul hpw.2 q3 (norm_nonneg _) (by positivity)
    have t2 := mul_le_mul hlo ex150.1 (by positivity) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left t1 (by positivity)).trans (le_trans ?_ t2)
    norm_num
  have G2 : ‖prod12 (1 - c64 (x, y))‖ * ‖Complex.exp (-(shiftE (1 - c64 (x, y)) + r))‖ /
        (‖(1 - c64 (x, y) + 12) ^ 12‖ * ‖sinP (c64 (x, y)) / (val M : ℂ)‖) * (Real.pi / shiftC) ≤ 2 ^ 400 := by
    have t1 := mul_le_mul hpw.1 q2 (by norm_num) (norm_nonneg _)
    have t2 := mul_le_mul pmod.2 ex150.2 (norm_nonneg _) (by positivity)
    have t3 := div_le_div₀ (by positivity) t2 (by norm_num) t1
    refine (mul_le_mul t3 K2 (zero_le_one.trans K1) (by positivity)).trans ?_
    rw [one_mul, div_div_eq_mul_div, div_one, ← pow_add, mul_assoc,
      show (2 : ℝ) * 2 ^ 20 = 2 ^ 21 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [← nG] at G1 G2
  clear nG
  change NClose64 ((_ : Binary64) / M * d64 wBig, (_ : Binary64) / M * d64 wBig) _ _
  generalize prod12 (1 - c64 (x, y)) * Complex.exp (-(shiftE (1 - c64 (x, y)) + r)) /
      ((1 - c64 (x, y) + 12) ^ 12 * (sinP (c64 (x, y)) / (val M : ℂ))) * ((Real.pi / shiftC : ℝ) : ℂ) = γ
    at g F G1 G2
  change Rl (divF _ _ _) _ _ at g
  generalize divF _ _ _ = Z at g ⊢
  set k := shiftErr (1 - c64 (x, y)) + 1013 / 10 + (ρ + 553 / 10) + 71 / 10 with hk
  have k2 : k ≤ 2 ^ 11 := by rw [hk]; norm_num; linarith only [s1, r0.2]
  have P5 : (0 : ℝ) < 2 ^ 500 := by positivity
  have eN : ‖Complex.Gamma (c64 (x, y))‖ * val M = 2 ^ 500 * ‖γ‖ := by
    rw [F, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos M0, abs_of_pos P5]
    field_simp
  have N1 : 1 / 2 ^ 400 ≤ ‖Complex.Gamma (c64 (x, y))‖ := by
    refine le_of_mul_le_mul_right ?_ M0
    rw [eN]
    refine (mul_le_mul_of_nonneg_left hp.hi (by positivity)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left G1 P5.le))
    rw [show (600 : ℕ) = 400 + 200 by norm_num, show (500 : ℕ) = 250 + 250 by norm_num, pow_add, pow_add,
      ← mul_assoc, one_div_mul_cancel (by positivity), one_mul, mul_assoc,
      mul_one_div_cancel (by positivity), mul_one]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have bZ := g.norm_le
  have bZ' : ‖c64 Z‖ ≤ 2 ^ 401 := by
    refine bZ.trans ((mul_le_mul_of_nonneg_right (show 1 + k * (1 / 2 ^ 53) ≤ 2 by
      norm_num at k2 ⊢; linarith only [k2]) (norm_nonneg _)).trans ?_)
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right G2 (by norm_num)
  have w1 := last_part g.1.1 hp.fM hp.lo ((Complex.abs_re_le_norm (c64 Z)).trans bZ') eN N1 k2
    ((Complex.abs_re_le_norm (c64 Z - γ)).trans g.2) (Complex.abs_re_le_norm γ)
  have w2 := last_part g.1.2 hp.fM hp.lo ((Complex.abs_im_le_norm (c64 Z)).trans bZ') eN N1 k2
    ((Complex.abs_im_le_norm (c64 Z - γ)).trans g.2) (Complex.abs_im_le_norm γ)
  have e1 : (Complex.Gamma (c64 (x, y))).re = γ.re / val M * 2 ^ 500 := by
    rw [F, Complex.re_mul_ofReal, Complex.div_ofReal_re]
  have e2 : (Complex.Gamma (c64 (x, y))).im = γ.im / val M * 2 ^ 500 := by
    rw [F, Complex.im_mul_ofReal, Complex.div_ofReal_im]
  rw [← e1] at w1
  rw [← e2] at w2
  -- the budget
  have kk : k + 201 / 100 ≤ 2 ^ (8 : ℤ) * (1 + kap (c64 (x, y))) := by
    have a1 := norm_le_half (z := c64 (x, y)) (fun h => h0 (congrArg Complex.im h)) h1
    change _ ≤ 1 / 2 + 28 / 10 * kap _ at a1
    have a2 := norm_sub_le (1 / 2) (c64 (x, y))
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, show (1 / 2 : ℂ) - c64 (x, y) = 1 - c64 (x, y) - 1 / 2 by ring] at a2
    have a3 := norm_sub_le 1 (c64 (x, y))
    rw [norm_one] at a3
    have a4 : |val y| ≤ ‖c64 (x, y)‖ := Complex.abs_im_le_norm (c64 (x, y))
    have k0 : 0 ≤ kap (c64 (x, y)) := by unfold kap; positivity
    rw [hk, hρ]
    unfold shiftErr
    norm_num
    linarith only [a1, a2, a3, a4, k0]
  have fin : (k + 201 / 100) * (1 / 2 ^ 53) * ‖Complex.Gamma (c64 (x, y))‖ ≤
      2 ^ (8 : ℤ) * (1 + kap (c64 (x, y))) * F64.ulp ‖Complex.Gamma (c64 (x, y))‖ := by
    rw [mul_assoc]
    exact mul_le_mul kk (le_ulp (norm_nonneg _)) (by positivity)
      (by have : 0 ≤ kap (c64 (x, y)) := by unfold kap; positivity
          positivity)
  exact ⟨w1.mono fin, w2.mono fin⟩

end Mathri.Complex.Tgamma.F64
