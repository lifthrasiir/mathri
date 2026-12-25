/-
The kernels of the binary64 `exprel` and `log1mexp`, within 8 ulps in round-to-nearest, from any `e^x` (`E`), `e^x - 1` (`M`), `log(1 + x)` (`L`) and `log x` (`G`) within one
ulp; `u = 2^-53`:

* `M(y)/y`: `3.1u` (`ex_ker`); past `709`, where `e^y` may overflow, `E(y/2)·(E(y/2)/y)`: `6.1u`
  (`ex_top`);
* `L(-E(y))` for `e^y ≤ 1/2`, `G(-M(y))` above: the error `2u` of the argument grows by
  `1/log 2 < 1.4428`, and the logarithm adds an ulp: `5u` (`lm_low`, `lm_high`).
-/
module

public import Mathri.Special.Logistic.F64.Ulp
public import Mathri.Special.Exprel.Real
public import Mathri.Expm1.Spec
public import Mathri.Log1p.Spec
public import Mathri.Log.Spec
import Mathri.F64.EFT
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Within `8u`, relatively, is within 8 ulps. -/
theorem p3_of_rel {a v : ℝ} (h : |a - v| ≤ 8 / 2 ^ 53 * |v|) : |a - v| ≤ 2 ^ (3 : ℤ) * ulp v := by
  have := ulp_ge' v
  norm_num at this h ⊢; linarith only [this, h]

theorem inv_pow_le' {m n : ℕ} (h : m ≤ n) : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem mul_rel' {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : 1 / 2 ^ 1000 ≤ |val a * val b|)
    (h1 : |val a * val b| ≤ 2 ^ 1023) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 101 / 100 / 2 ^ 53 * |val a * val b| := by
  have hf := mul_fin ha hb (by rw [two_1023]; exact h1)
  exact ⟨hf, by rw [mul_val hf]; exact round_rel h0⟩

/-! ## `exprel` -/

/-- `M(y)/y`. -/
theorem ex_ker {M : Binary64 → Binary64} (hM : Mathri.Expm1.Expm1Spec64 M 0) {y : Binary64}
    (hy : Fin64 y) (h1 : val y ≤ 709) (h0 : 1 / 2 ^ 61 ≤ |val y|) (h2 : |val y| ≤ 2 ^ 900) :
    Fin64 (M y / y) ∧ |val (M y / y) - exprel (val y)| ≤ 8 / 2 ^ 53 * |exprel (val y)| := by
  have hl := Real.log_two_gt_d9
  have y0 : val y ≠ 0 := by
    intro h; rw [h, abs_zero] at h0; exact absurd h0 (not_le.2 (by positivity))
  have yp := abs_pos.2 y0
  obtain ⟨mf, mv⟩ := hM.1 y hy (by linarith only [h1, hl])
  rw [zpow_zero, one_mul] at mv
  -- `2^-64 ≤ |e^y - 1|`
  have lo : 1 / 2 ^ 63 ≤ |Real.exp (val y) - 1| := by
    by_cases hs : |val y| ≤ 1
    · have := abs_expm1_ge hs; norm_num at h0 ⊢; linarith only [this, h0]
    · push Not at hs
      rcases lt_abs.1 hs with h | h
      · have := Real.add_one_le_exp (val y)
        rw [abs_of_nonneg (by linarith only [this, h])]; norm_num; linarith only [this, h]
      · have h4 := Real.exp_le_exp.2 (by linarith only [h] : val y ≤ -1)
        have h5 := Real.exp_neg_one_lt_d9
        rw [abs_of_nonpos (by linarith only [h4, h5])]; norm_num; linarith only [h4, h5]
  have hi : |Real.exp (val y) - 1| ≤ 2 ^ 1023 := by
    have hh : Real.exp (val y) ≤ 2 ^ 1023 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 1023), Real.exp_le_exp, Real.log_pow]
      push_cast; linarith only [h1, hl]
    have := Real.exp_pos (val y)
    have h3 : (1 : ℝ) ≤ 2 ^ 1023 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hh, this, h3]
  have hu := ulp_rel (z := Real.exp (val y) - 1) ((inv_pow_le' (by norm_num)).trans lo)
  set n := Real.exp (val y) - 1
  have h3 := mv.trans hu
  have n1 : 1 / 2 ^ 64 ≤ |val (M y)| := by
    have := abs_sub_abs_le_abs_sub n (val (M y))
    rw [abs_sub_comm n] at this
    norm_num at lo h3 ⊢; linarith only [this, lo, h3]
  -- the quotient
  have e1 : val (M y) / val y - n / val y = (val (M y) - n) / val y := by ring
  have e2 : |val (M y) / val y - n / val y| ≤ 1 / 2 ^ 52 * |n / val y| := by
    rw [e1, abs_div, abs_div, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h3 yp.le
  have rlo : 1 / 2 ^ 1000 ≤ |val (M y) / val y| := by
    rw [abs_div, le_div_iff₀ yp]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    exact this.trans (le_trans (by norm_num) n1)
  have Fhi : |n / val y| ≤ 2 ^ 1022 := by
    by_cases hs : 4 ≤ val y
    · rw [abs_div, div_le_iff₀ yp, abs_of_pos (by linarith only [hs] : 0 < val y)]
      have : (2 : ℝ) ^ 1022 * 4 ≤ 2 ^ 1022 * val y := mul_le_mul_of_nonneg_left hs (by positivity)
      have e : (2 : ℝ) ^ 1023 ≤ 2 ^ 1022 * 4 := by norm_num
      exact hi.trans (e.trans this)
    · push Not at hs
      -- `|n| ≤ e^4 ≤ 2^6`, `|y| ≥ 2^-61`
      have h4 := exp_le_two_pow' (x := val y) 6 (by norm_num; linarith only [hs])
      have h5 := Real.exp_pos (val y)
      have h6 : |n| ≤ 64 := by norm_num at h4; rw [abs_le]; constructor <;> linarith only [h4, h5]
      rw [abs_div, div_le_iff₀ yp]
      have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 ^ 1022)
      exact h6.trans (le_trans (by norm_num) this)
  have k1 := abs_sub_abs_le_abs_sub (val (M y) / val y) (n / val y)
  have rhi : |val (M y) / val y| ≤ 2 ^ 1023 := by
    have e : (2 : ℝ) ^ 1023 = 2 * 2 ^ 1022 := by norm_num
    have h7 : 1 / 2 ^ 52 * |n / val y| ≤ 1 * |n / val y| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [k1, e2, Fhi, e, h7]
  obtain ⟨qf, qv⟩ := div_rel mf hy y0 rlo rhi
  refine ⟨qf, ?_⟩
  unfold exprel
  rw [ite_eq_right y0]
  have k2 := abs_sub_le (val (M y / y)) (val (M y) / val y) (n / val y)
  have := abs_nonneg (n / val y)
  norm_num at qv e2 ⊢; linarith only [k1, k2, qv, e2, this]

/-- The value from `709` on: `e·(e/y)`, `e = E(y/2)`. -/
def exTop (E : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  E (y * f64w 0x3fe0000000000000) * (E (y * f64w 0x3fe0000000000000) / y)

theorem ex_top {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {y : Binary64}
    (hy : Fin64 y) (h1 : 709 ≤ val y) (h2 : val y ≤ 717)
    (hF : exprel (val y) ≤ (1 - 1 / 2 ^ 45) * 2 ^ 1024) :
    Fin64 (exTop E y) ∧ |val (exTop E y) - exprel (val y)| ≤ 8 / 2 ^ 53 * |exprel (val y)| := by
  obtain ⟨c1, c2⟩ := half_spec
  have y0 : 0 < val y := by linarith only [h1]
  have eh : val y * val (f64w 0x3fe0000000000000) = val y / 2 := by rw [c2]; ring
  have hf : Fin64 (y * f64w 0x3fe0000000000000) := mul_fin hy c1 (by
    rw [eh, two_1023, abs_of_pos (by linarith only [y0])]
    exact le_trans (by linarith only [h2] : val y / 2 ≤ 1000) (by norm_num))
  have hv : val (y * f64w 0x3fe0000000000000) = val y / 2 := by
    rw [mul_exact hf (by
      rw [eh]
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hy) 9 (by
        rw [abs_of_pos y0]; norm_num; linarith only [h1])
      have n1 : (n : ℝ) < 2 ^ 53 := by norm_num at hn; norm_num; linarith only [hn, h2]
      have n0 : (0 : ℝ) < n := by norm_num at hn; linarith only [hn, y0]
      have n1' : n < 2 ^ 53 := by exact_mod_cast n1
      have n0' : 0 < n := by exact_mod_cast n0
      exact ⟨n, -44, by rw [hn]; norm_num; ring, by rw [abs_of_pos n0']; exact n1', by norm_num⟩), eh]
  obtain ⟨ef, ev, el, eu⟩ := exp_rel hE hf (by
    rw [hv, abs_of_pos (by linarith only [y0])]; linarith only [h2])
  rw [hv] at ev el eu
  have ehi := exp_le_two_pow' (x := val y / 2) 520 (by norm_num; linarith only [h2])
  have elo : 1 ≤ Real.exp (val y / 2) := Real.one_le_exp (by linarith only [y0])
  have sq : Real.exp (val y / 2) * Real.exp (val y / 2) = Real.exp (val y) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold exTop
  set A := Real.exp (val y / 2)
  set x := E (y * f64w 0x3fe0000000000000)
  obtain ⟨e1, e2⟩ := abs_le.1 ev
  norm_num at e1 e2
  have x0 : 1 / 2 ≤ val x := by linarith only [e1, elo]
  have xp : 0 < val x := by linarith only [x0]
  have x1 : val x ≤ 2 ^ 521 := by norm_num at ehi ⊢; linarith only [e2, ehi]
  have qp : 0 < val x / val y := div_pos xp y0
  obtain ⟨qf, qv⟩ := div_rel ef hy y0.ne'
    (by rw [abs_of_pos qp, le_div_iff₀ y0]
        have : (1 : ℝ) / 2 ^ 1000 * val y ≤ 1 / 2 ^ 1000 * 717 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        exact this.trans (le_trans (by norm_num) x0))
    (by rw [abs_of_pos qp, div_le_iff₀ y0]
        have : (2 : ℝ) ^ 1023 * 709 ≤ 2 ^ 1023 * val y := mul_le_mul_of_nonneg_left h1 (by positivity)
        exact x1.trans (le_trans (by norm_num) this))
  rw [abs_of_pos qp] at qv
  set d := val (x / y)
  -- the exact values
  set B := A / val y with hB
  have B0 : 0 < B := by positivity
  have exy : val x / val y - B = (val x - A) / val y := by rw [hB]; ring
  have q1 : |val x / val y - B| ≤ 1 / 2 ^ 52 * B := by
    rw [exy, abs_div, abs_of_pos y0, hB, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ev y0.le
  obtain ⟨b1, b2⟩ := abs_le.1 q1
  obtain ⟨v1, v2⟩ := abs_le.1 qv
  norm_num at b1 b2 v1 v2
  have d1 : |d - B| ≤ 302 / 100 / 2 ^ 53 * B := by
    rw [abs_le]; norm_num; constructor <;> linarith only [b1, b2, v1, v2, B0]
  obtain ⟨w1, w2⟩ := abs_le.1 d1
  norm_num at w1 w2
  have dp : 0 < d := by linarith only [w1, B0]
  -- the product
  have A0 : 0 < A := by linarith only [elo]
  have P0 : 0 < A * B := mul_pos A0 B0
  have p1 : |val x * d - A * B| ≤ 503 / 100 / 2 ^ 53 * (A * B) := by
    have e : val x * d - A * B = (val x - A) * d + A * (d - B) := by ring
    have g1 : |(val x - A) * d| ≤ 1 / 2 ^ 52 * A * ((1 + 1 / 2 ^ 50) * B) := by
      rw [abs_mul, abs_of_pos dp]
      exact mul_le_mul ev (by norm_num; linarith only [w2, B0]) dp.le (by positivity)
    have g2 : |A * (d - B)| ≤ A * (302 / 100 / 2 ^ 53 * B) := by
      rw [abs_mul, abs_of_pos A0]; exact mul_le_mul_of_nonneg_left d1 A0.le
    rw [e]
    have g3 := abs_add_le ((val x - A) * d) (A * (d - B))
    refine (g3.trans (add_le_add g1 g2)).trans ?_
    rw [show 1 / 2 ^ 52 * A * ((1 + 1 / 2 ^ 50) * B) + A * (302 / 100 / 2 ^ 53 * B) =
      (1 / 2 ^ 52 * (1 + 1 / 2 ^ 50) + 302 / 100 / 2 ^ 53) * (A * B) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) P0.le
  -- `A·B = e^y/y`, `exprel y = (e^y - 1)/y`
  have eF : exprel (val y) = A * B - 1 / val y := by
    unfold exprel; rw [ite_eq_right y0.ne', ← sq, hB]; ring
  have iy : 1 / val y ≤ 1 / 2 ^ 60 * (A * B) := by
    have h3 : (2 : ℝ) ^ 60 ≤ A * A := by
      rw [sq]
      have := two_pow_le_exp (x := -val y) 0
      have h4 := exp_le_two_pow (x := -val y) 60 (by push_cast; linarith only [h1])
      rw [Real.exp_neg, one_div] at h4
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).1 h4
    rw [hB, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ y0.le
    norm_num at h3 ⊢; linarith only [h3]
  have iy0 : 0 < 1 / val y := by positivity
  have iyl : 1 / 1000 ≤ 1 / val y := one_div_le_one_div_of_le y0 (by linarith only [h2])
  rw [eF] at hF ⊢
  set I := 1 / val y
  obtain ⟨p2, p3⟩ := abs_le.1 p1
  norm_num at iy p2 p3
  have xd0 : 0 < val x * d := mul_pos xp dp
  have hmax : |val x * d| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [abs_of_pos xd0, posMax_eq]
    norm_num at hF ⊢; linarith only [hF, p3, iy]
  have rf : Fin64 (x * (x / y)) := by
    unfold Fin64 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hMul]
    refine Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ fmt_ieee ef qf ?_
    rw [← abs_mul]; exact hmax
  have ab : 1 ≤ A * B * 1000 := by
    linarith only [iyl, iy, P0]
  have rv := round_rel (z := val x * d) (by
    rw [abs_of_pos xd0]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2000) (by linarith only [p2, ab]))
  rw [← mul_val rf, abs_of_pos xd0] at rv
  refine ⟨rf, ?_⟩
  rw [abs_of_pos (by linarith only [iy, P0, iy0] : 0 < A * B - I), abs_le]
  obtain ⟨r1, r2⟩ := abs_le.1 rv
  norm_num at r1 r2 ⊢
  constructor <;> linarith only [r1, r2, p2, p3, iy, iy0, P0]

/-! ## `log1mexp` -/

/-- `log(1 - b)` against `log(1 - a)` when `1 - a` is within `2·2^-53·c` relatively, and one ulp of a
logarithm more: the common end of both forms. `t`, `t'` are the exact and the computed argument of
the logarithm, `r` its result. -/
theorem log_step {t t' r : ℝ} (ht : 0 < t) (ht' : 0 < t') {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ 31 / 10 / 2 ^ 53 * -Real.log t) (hF : Real.log t < 0)
    (hlo : 1 / 2 ^ 900 ≤ -Real.log t)
    (h1 : |t' - t| ≤ d * t) (hs : d ≤ 1 / 1000) (hr : |r - Real.log t'| ≤ ulp (Real.log t')) :
    |r - Real.log t| ≤ 8 / 2 ^ 53 * |Real.log t| := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have hdt : d * t ≤ 1 / 1000 * t := mul_le_mul_of_nonneg_right hs ht.le
  have key : |Real.log t' - Real.log t| ≤ 101 / 100 * d := by
    have k1 := Real.log_le_sub_one_of_pos (div_pos ht' ht)
    have k2 := Real.log_le_sub_one_of_pos (div_pos ht ht')
    rw [Real.log_div ht'.ne' ht.ne'] at k1
    rw [Real.log_div ht.ne' ht'.ne'] at k2
    have i1 : t' / t - 1 = (t' - t) / t := by field_simp
    have i2 : t / t' - 1 = (t - t') / t' := by field_simp
    rw [i1] at k1; rw [i2] at k2
    have j1 : (t' - t) / t ≤ 101 / 100 * d := by
      rw [div_le_iff₀ ht]
      have := mul_nonneg hd0 ht.le
      linarith only [a2, this]
    have j2 : (t - t') / t' ≤ 101 / 100 * d := by
      rw [div_le_iff₀ ht']
      have h5 : d * (999 / 1000 * t) ≤ d * t' :=
        mul_le_mul_of_nonneg_left (by linarith only [a1, hdt]) hd0
      have := mul_nonneg hd0 ht.le
      linarith only [a1, h5, this]
    rw [abs_le]; constructor <;> linarith only [k1, k2, j1, j2]
  set F := Real.log t
  set F' := Real.log t'
  have k3 := abs_sub_abs_le_abs_sub F F'
  rw [abs_sub_comm] at k3
  have k4 := abs_sub_abs_le_abs_sub F' F
  rw [abs_of_neg hF] at k3 k4 ⊢
  have p : 0 < -F := by linarith only [hF]
  have e900 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 900) := by norm_num
  have hF' : 1 / 2 ^ 1000 ≤ |F'| := by
    refine e900.trans ?_
    norm_num at hd key ⊢
    norm_num at hlo
    linarith only [k3, key, hd, hlo, p]
  have hu := ulp_rel hF'
  have k5 := abs_sub_le r F' F
  norm_num at hd key hu ⊢
  linarith only [k5, hr, hu, key, k4, hd, p]

/-- `a/(1 - a) ≤ 1.445·(-log(1 - a))` for `a = e^x ≤ 1/2`: `log(1 + b) ≥ b·log 2` for `b ≤ 1`. -/
theorem kappa_half {x : ℝ} (h : Real.exp x ≤ 1 / 2) :
    Real.exp x / (1 - Real.exp x) ≤ 1445 / 1000 * -log1mexp x := by
  unfold log1mexp
  have h0 := Real.exp_pos x
  set a := Real.exp x
  have pt : 0 < 1 - a := by linarith only [h]
  have b0 : 0 < a / (1 - a) := by positivity
  have b1 : a / (1 - a) ≤ 1 := by rw [div_le_one pt]; linarith only [h]
  have e : -Real.log (1 - a) = Real.log (1 + a / (1 - a)) := by
    rw [← Real.log_inv]; congr 1; field_simp; ring
  rw [e]
  set b := a / (1 - a)
  have hb := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) b0.le b1
  have h3 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) b) hb
  rw [Real.log_rpow (by norm_num), show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h3
  have hl := Real.log_two_gt_d9
  have h4 := mul_le_mul_of_nonneg_left hl.le b0.le
  linarith only [h3, h4, b0]

/-- `L(-E(y))` for `-600 ≤ y`, `e^y ≤ 1/2`. -/
theorem lm_low {E L : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) {y : Binary64} (hy : Fin64 y) (h1 : -600 ≤ val y)
    (h2 : Real.exp (val y) ≤ 1 / 2) :
    Fin64 (L (-(E y))) ∧
      |val (L (-(E y))) - log1mexp (val y)| ≤ 8 / 2 ^ 53 * |log1mexp (val y)| := by
  have hy0 : val y < 0 := by
    by_contra h; have := Real.one_le_exp (not_lt.1 h); linarith only [this, h2]
  obtain ⟨ef, ev, -, -⟩ := exp_rel hE hy (abs_le.2 ⟨by linarith only [h1], by linarith only [hy0]⟩)
  have A0 := Real.exp_pos (val y)
  have Fg := log1mexp_ge hy0
  have Fn := log1mexp_neg hy0
  have hAlo := two_pow_le_exp (x := val y) 900 (by norm_num; linarith only [h1])
  -- `a/(1 - a) ≤ 1.4428·(-log(1 - a))`
  have hk : Real.exp (val y) / (1 - Real.exp (val y)) ≤ 1445 / 1000 * -log1mexp (val y) :=
    kappa_half h2
  set A := Real.exp (val y)
  set e := val (E y)
  obtain ⟨e1, e2⟩ := abs_le.1 ev
  norm_num at e1 e2
  have pt : 0 < 1 - A := by linarith only [h2]
  have pt' : 0 < 1 - e := by linarith only [h2, e2]
  have vz : val (-(E y)) = -e := val_neg ef
  obtain ⟨lf, lv⟩ := hL.1 (-(E y)) (neg_fin ef) (by rw [vz]; linarith only [pt'])
  rw [zpow_zero, one_mul, vz, ← sub_eq_add_neg] at lv
  refine ⟨lf, ?_⟩
  have hF : log1mexp (val y) = Real.log (1 - A) := rfl
  rw [hF] at Fg Fn hk ⊢
  have hq : 0 < A / (1 - A) := by positivity
  refine log_step (d := 1 / 2 ^ 52 * (A / (1 - A))) pt pt' (by positivity) ?_ Fn
    (hAlo.trans Fg) ?_ ?_ lv
  · norm_num at hk ⊢; linarith only [hk, Fn]
  · have e3 : 1 / 2 ^ 52 * (A / (1 - A)) * (1 - A) = 1 / 2 ^ 52 * A := by field_simp
    rw [e3, show 1 - e - (1 - A) = -(e - A) by ring, abs_neg]; exact ev
  · have : A / (1 - A) ≤ 1 := by rw [div_le_one pt]; linarith only [h2]
    norm_num; linarith only [this]

/-- `G(-M(y))` for `0.49 ≤ e^y`. -/
theorem lm_high {M G : Binary64 → Binary64} (hM : Mathri.Expm1.Expm1Spec64 M 0)
    (hG : Mathri.Log.LogSpec64 G 0) {y : Binary64} (hy : Fin64 y) (h1 : val y < 0)
    (h2 : 49 / 100 ≤ Real.exp (val y)) (hsm : 1 / 2 ^ 1000 ≤ 1 - Real.exp (val y)) :
    Fin64 (G (-(M y))) ∧
      |val (G (-(M y))) - log1mexp (val y)| ≤ 8 / 2 ^ 53 * |log1mexp (val y)| := by
  have hl := Real.log_two_gt_d9
  obtain ⟨mf, mv⟩ := hM.1 y hy (by linarith only [h1, hl])
  rw [zpow_zero, one_mul] at mv
  have pt : 0 < 1 - Real.exp (val y) := by linarith only [exp_lt h1]
  have en : |Real.exp (val y) - 1| = 1 - Real.exp (val y) := by
    rw [abs_of_neg (by linarith only [pt])]; ring
  have hu := ulp_rel (z := Real.exp (val y) - 1) (by rw [en]; exact hsm)
  rw [en] at hu
  set A := Real.exp (val y)
  have h3 := mv.trans hu
  have vz : val (-(M y)) = -val (M y) := val_neg mf
  have h4 : |-val (M y) - (1 - A)| ≤ 1 / 2 ^ 52 * (1 - A) := by
    rw [show -val (M y) - (1 - A) = -(val (M y) - (A - 1)) by ring, abs_neg]; exact h3
  have pt' : 0 < -val (M y) := by
    have := (abs_le.1 h4).1; norm_num at this; linarith only [this, pt]
  obtain ⟨gf, gv⟩ := hG.1 (-(M y)) (neg_fin mf) (by rw [vz]; exact pt')
  rw [zpow_zero, one_mul, vz] at gv
  refine ⟨gf, ?_⟩
  have hF : log1mexp (val y) = Real.log (1 - A) := rfl
  rw [hF]
  have h5 : Real.log (1 - A) ≤ -(673 / 1000) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 - A) * 2)
    rw [Real.log_mul pt.ne' (by norm_num)] at this; linarith only [this, hl, h2]
  refine log_step (d := 1 / 2 ^ 52) pt pt' (by positivity) ?_ (by linarith only [h5]) ?_ h4
    (by norm_num) gv
  · norm_num; linarith only [h5]
  · exact le_trans (by norm_num) (by linarith only [h5] : (1 : ℝ) / 2 ≤ -Real.log (1 - A))

end Mathri.Special.Exprel
