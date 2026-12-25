/-
`mathri_silu_p3` keeps its promise (`siluD_spec`): within `2^3` ulp of `silu x` in round-to-nearest.
Relative errors in units of `2^-54`, an ulp being at least `2` of them:

* `|x| ≤ 689`: `e^-x` 5, the sum and the quotient at most 4 each: 13, and the underflow of the last
  rounding, at most an ulp;
* `-760 ≤ x < -689`: `x·e^x` for `x·e^x/(1 + e^x)` less than 1, `e^(x/2)` twice, 5 each, the two
  products 2 each: 15, and half an ulp;
* `x < -760`: `|silu x| < 2^-1074`; `x > 689`: `x - silu x < x·2^-900`.
-/
module

public import Mathri.Special.Silu.F64.P3.Fn
public import Mathri.Special.Silu.Spec
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Ops
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Silu.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

private theorem consts : (Fin64 (f64w wOne) ∧ val (f64w wOne) = 1) ∧
    (Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2) ∧
    (Fin64 (f64w w689) ∧ val (f64w w689) = 689) ∧
    (Fin64 (f64w wM689) ∧ val (f64w wM689) = -689) ∧
    (Fin64 (f64w wM760) ∧ val (f64w wM760) = -760) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := w689) (q := 689) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wM689) (q := -689) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := wM760) (q := -760) (by decide +kernel)
  exact ⟨⟨f1, by unfold f64w; rw [v1]; norm_num⟩, ⟨f2, by unfold f64w; rw [v2]; norm_num⟩,
    ⟨f3, by unfold f64w; rw [v3]; norm_num⟩, ⟨f4, by unfold f64w; rw [v4]; norm_num⟩,
    ⟨f5, by unfold f64w; rw [v5]; norm_num⟩⟩

/-- `e^689 > 2^900`. -/
private theorem exp689 : (2 : ℝ) ^ 900 ≤ Real.exp 689 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 689 = Real.exp 1 ^ 689 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.7 : ℝ) ^ 689 ≤ Real.exp 1 ^ 689 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) 689
  rw [e]
  refine le_trans ?_ h2
  norm_num

/-- `silu x` between `x·e^x·(1 - e^x)` and `x·e^x`, for `x < 0`: `x·e^x/(1 + e^x)`. -/
private theorem silu_alt (x : ℝ) : silu x = x * Real.exp x / (1 + Real.exp x) := by
  unfold silu
  have h : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h1 := Real.exp_pos x
  have h2 := Real.exp_pos (-x)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-x) * h

/-! ## The main path -/

/-- `x/(1 + E)`, on reals. -/
private theorem main_real {x E V d y : ℝ} (hV0 : 0 < V) (hE : |E - V| ≤ 5 / 2 ^ 54 * V)
    (hd : |d - (1 + E)| ≤ 2 * u * |1 + E| + 2 * η) (hy : |y - x / d| ≤ 2 * u * |x / d| + 2 * η) :
    |y - x / (1 + V)| ≤ 14 / 2 ^ 54 * |x / (1 + V)| + 2 * η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  rw [hu] at hd hy
  have hD : 0 < 1 + V := by linarith only [hV0]
  have h1 := abs_add_le (1 + V) (E - V)
  rw [show 1 + V + (E - V) = 1 + E by ring, abs_of_pos hD] at h1
  have h2 := abs_add_le (d - (1 + E)) (E - V)
  rw [show d - (1 + E) + (E - V) = d - (1 + V) by ring] at h2
  have hdD : |d - (1 + V)| ≤ (9 / 2 ^ 54 + 1 / 2 ^ 60) * (1 + V) := by
    linarith only [h1, h2, hd, hE, hη, hV0]
  have hd1 : (1 + V) * (1 - 10 / 2 ^ 54) ≤ d := by
    have := (abs_le.1 hdD).1; linarith only [this, hD]
  have hd0 : 0 < d := lt_of_lt_of_le (mul_pos hD (by norm_num)) hd1
  set Q := x / (1 + V) with hQ
  have hx : x = Q * (1 + V) := by rw [hQ]; field_simp
  have hq1 : |x / d - Q| ≤ (9 / 2 ^ 54 + 1 / 2 ^ 59) * |Q| := by
    have e : x / d - Q = Q * ((1 + V) - d) / d := by rw [hx]; field_simp
    rw [e, abs_div, abs_mul, abs_of_pos hd0, div_le_iff₀ hd0, abs_sub_comm]
    have t1 := mul_le_mul_of_nonneg_left hdD (abs_nonneg Q)
    have t2 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg Q)
    have t3 := mul_nonneg (abs_nonneg Q) hD.le
    linarith only [t1, t2, t3]
  have ha := abs_add_le (x / d - Q) Q
  rw [sub_add_cancel] at ha
  have hs := abs_add_le (y - x / d) (x / d - Q)
  rw [sub_add_sub_cancel] at hs
  have hQ0 := abs_nonneg Q
  linarith only [hs, hy, ha, hq1, hQ0]

/-- From a relative error and an underflow term to ulps. -/
private theorem to_ulp {y v : ℝ} (h : |y - v| ≤ 14 / 2 ^ 54 * |v| + 2 * η) :
    |y - v| ≤ 2 ^ (3 : ℤ) * ulp v := by
  have h1 := ulp_ge v
  have h2 := ulp64_ge_min v
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by norm_num [η]
  have h3 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h4 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  rw [h3] at h1
  rw [hη] at h
  rw [h4]
  clear hη
  generalize (2 : ℝ) ^ (-1074 : ℤ) = t at h h2
  linarith only [h, h1, h2]

private theorem to_ulp' {y v : ℝ} (h : |y - v| ≤ 15 / 2 ^ 54 * |v| + η) :
    |y - v| ≤ 2 ^ (3 : ℤ) * ulp v := by
  have h1 := ulp_ge v
  have h2 := ulp64_ge_min v
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by norm_num [η]
  have h3 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h4 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  rw [h3] at h1
  rw [← hη] at h2
  rw [h4]
  clear hη
  generalize η = t at h h2
  linarith only [h, h1, h2]

private theorem le_big {r : ℝ} {k : ℤ} (hk : k ≤ 1023) (h : |r| ≤ 2 ^ k) : |r| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) hk)

/-- `e^t ≤ 2^1000` for `t ≤ 689`. -/
private theorem exp_up {t : ℝ} (h : t ≤ 689) : Real.exp t ≤ 2 ^ 1000 := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 689 = Real.exp 1 ^ 689 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 689 ≤ (2.7183 : ℝ) ^ 689 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 689
  refine (Real.exp_le_exp.2 h).trans ?_
  rw [e]
  exact h2.trans (by norm_num)

private theorem main_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 689) :
    Fin64 (div64M m x (add64M m (f64w wOne) (Exp.expE T512 m (-x)))) ∧
      |val (div64M m x (add64M m (f64w wOne) (Exp.expE T512 m (-x)))) - silu (val x)| ≤
        2 ^ (3 : ℤ) * ulp (silu (val x)) := by
  obtain ⟨⟨onf, onv⟩, -⟩ := consts
  have nf := neg_fin hx
  have nv := val_neg hx
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK m nf (by
    rw [nv, abs_neg]; linarith only [h])
  rw [nv] at Ee
  set V := Real.exp (-val x) with hV
  set E := Exp.expE T512 m (-x)
  have hV0 : 0 < V := Real.exp_pos _
  have hVu : V ≤ 2 ^ 1000 := exp_up (by have := (abs_le.1 h).1; linarith only [this])
  have hz : (2 : ℝ) ^ (1002 : ℤ) = 4 * 2 ^ 1000 := by norm_num
  have h1000 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have hEV := abs_le.1 Ee
  obtain ⟨df, de⟩ := addM_err (m := m) onf Ef (le_big (k := 1002) (by norm_num) (by
    rw [onv, hz, abs_le]
    constructor <;> linarith only [hEV.1, hEV.2, hV0, hVu, h1000]))
  rw [onv] at de
  set d := ExecFloat.Binary.add (f64w wOne) E m with hd
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  have hd1 : 1 / 2 ≤ val d := by
    have hde := de
    rw [hu, abs_of_pos (by linarith only [hEV.1, hV0] : (0 : ℝ) < 1 + val E)] at hde
    linarith only [(abs_le.1 hde).1, hEV.1, hV0, hη]
  obtain ⟨yf, ye⟩ := divM_err m hx df (by linarith only [hd1] : (0 : ℝ) < val d).ne'
    (le_big (k := 11) (by norm_num) (by
      rw [abs_div, abs_of_pos (by linarith only [hd1] : (0 : ℝ) < val d),
        div_le_iff₀ (by linarith only [hd1]), show (2 : ℝ) ^ (11 : ℤ) = 2048 by norm_num]
      linarith only [h, hd1]))
  have hr := main_real hV0 Ee de ye
  exact ⟨yf, to_ulp hr⟩

/-! ## The left tail -/

private theorem tail_real {x W E t y : ℝ} (hW : 1 / 2 ^ 600 ≤ W) (hW1 : W ≤ 1 / 2 ^ 100)
    (hx : 1 ≤ |x|) (hE : |E - W| ≤ 5 / 2 ^ 54 * W) (ht : |t - x * E| ≤ u * |x * E| + η)
    (hy : |y - t * E| ≤ u * |t * E| + η) :
    |y - x * (W * W) / (1 + W * W)| ≤ 15 / 2 ^ 54 * |x * (W * W) / (1 + W * W)| + η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 70 * (1 / 2 ^ 600) := by norm_num [η]
  have hη0 : 0 ≤ η := by norm_num [η]
  rw [hu] at ht hy
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hx0 : 0 < |x| := by linarith only [hx]
  -- `E = W(1 + e)`
  obtain ⟨e, he, hEe⟩ : ∃ e, |e| ≤ 5 / 2 ^ 54 ∧ E = W * (1 + e) := by
    refine ⟨(E - W) / W, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hW0, div_le_iff₀ hW0]; exact hE
  have hxW : 1 / 2 ^ 600 ≤ |x| * W := by
    have := mul_le_mul hx hW (by positivity) hx0.le; linarith only [this]
  have hp0 : 0 < |x| * W := mul_pos hx0 hW0
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have h1e : |1 + e| ≤ 1 + 5 / 2 ^ 54 := by rw [abs_le]; constructor <;> linarith only [e1, e2]
  -- `t = x·W·(1 + f)`, `|f| ≤ 7.1·2^-54`
  have htW : |t - x * W| ≤ (7 / 2 ^ 54 + 1 / 2 ^ 60) * (|x| * W) := by
    have a1 : |x * E| ≤ (|x| * W) * (1 + 5 / 2 ^ 54) := by
      rw [hEe, ← mul_assoc, abs_mul, abs_mul, abs_of_pos hW0]
      exact mul_le_mul_of_nonneg_left h1e hp0.le
    have a2 : |x * E - x * W| ≤ (|x| * W) * (5 / 2 ^ 54) := by
      rw [hEe, show x * (W * (1 + e)) - x * W = x * W * e by ring, abs_mul, abs_mul,
        abs_of_pos hW0]
      exact mul_le_mul_of_nonneg_left he hp0.le
    have a3 := abs_add_le (t - x * E) (x * E - x * W)
    rw [sub_add_sub_cancel] at a3
    linarith only [a1, a2, a3, ht, hη, hxW, hp0]
  set P := |x| * W * W with hP
  have hP0 : 0 < P := mul_pos hp0 hW0
  have htE : |t * E - x * (W * W)| ≤ (12 / 2 ^ 54 + 1 / 2 ^ 59) * P := by
    have e3 : t * E - x * (W * W) = (t - x * W) * W * (1 + e) + x * W * W * e := by rw [hEe]; ring
    have b1 : |(t - x * W) * W * (1 + e)| ≤
        (7 / 2 ^ 54 + 1 / 2 ^ 60) * (|x| * W) * W * (1 + 5 / 2 ^ 54) := by
      rw [abs_mul, abs_mul, abs_of_pos hW0]
      exact mul_le_mul (mul_le_mul_of_nonneg_right htW hW0.le) h1e (abs_nonneg _) (by positivity)
    have b2 : |x * W * W * e| ≤ P * (5 / 2 ^ 54) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hW0]
      exact mul_le_mul_of_nonneg_left he hP0.le
    have b3 := abs_add_le ((t - x * W) * W * (1 + e)) (x * W * W * e)
    rw [e3]
    have b4 : (7 / 2 ^ 54 + 1 / 2 ^ 60) * (|x| * W) * W * (1 + 5 / 2 ^ 54) =
        (7 / 2 ^ 54 + 1 / 2 ^ 60) * (1 + 5 / 2 ^ 54) * P := by rw [hP]; ring
    rw [b4] at b1
    linarith only [b1, b2, b3, hP0]
  have hPa : |x * (W * W)| = P := by
    rw [abs_mul, abs_of_pos (mul_pos hW0 hW0), hP]; ring
  have c1 := abs_add_le (t * E - x * (W * W)) (x * (W * W))
  rw [sub_add_cancel, hPa] at c1
  have c2 := abs_add_le (y - t * E) (t * E - x * (W * W))
  rw [sub_add_sub_cancel] at c2
  -- the denominator
  have hWW : 0 < W * W := mul_pos hW0 hW0
  have hWW1 : W * W ≤ 1 / 2 ^ 100 := by
    have : W * W ≤ 1 / 2 ^ 100 * 1 :=
      mul_le_mul hW1 (hW1.trans (by norm_num)) hW0.le (by positivity)
    linarith only [this]
  have hD : 0 < 1 + W * W := by linarith only [hWW]
  set Q := x * (W * W) / (1 + W * W) with hQ
  have hQa : |Q| * (1 + W * W) = P := by
    rw [hQ, abs_div, abs_of_pos hD, hPa]; field_simp
  have hQ0 := abs_nonneg Q
  have d1 : |x * (W * W) - Q| ≤ 1 / 2 ^ 100 * |Q| := by
    have e4 : x * (W * W) - Q = Q * (W * W) := by rw [hQ]; field_simp; ring
    rw [e4, abs_mul, abs_of_pos hWW, mul_comm]
    exact mul_le_mul_of_nonneg_right hWW1 hQ0
  have d2 : P ≤ |Q| * (1 + 1 / 2 ^ 100) := by
    rw [← hQa]; exact mul_le_mul_of_nonneg_left (by linarith only [hWW1]) hQ0
  have d3 := abs_add_le (y - x * (W * W)) (x * (W * W) - Q)
  rw [sub_add_sub_cancel] at d3
  linarith only [d1, d2, d3, c1, c2, hy, htE, hQ0, hη0, hP0]

private theorem tail_spec {x : Binary64} (hx : Fin64 x) (h1 : -760 ≤ val x)
    (h2 : val x < -689) :
    Fin64 (mul64M .nearest (mul64M .nearest x (Exp.expE T512 .nearest (mul64M .nearest x (f64w wHalf))))
        (Exp.expE T512 .nearest (mul64M .nearest x (f64w wHalf)))) ∧
      |val (mul64M .nearest (mul64M .nearest x
          (Exp.expE T512 .nearest (mul64M .nearest x (f64w wHalf))))
        (Exp.expE T512 .nearest (mul64M .nearest x (f64w wHalf)))) - silu (val x)| ≤
        2 ^ (3 : ℤ) * ulp (silu (val x)) := by
  obtain ⟨-, ⟨hf, hv⟩, -⟩ := consts
  have hxa : |val x| ≤ 760 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hx1 : 1 ≤ |val x| := by rw [abs_of_neg (by linarith only [h2])]; linarith only [h2]
  have hgr : OnGrid (val x * (1 / 2)) := by
    have := onGrid_half (onGrid_val hx) (le_trans (by
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) hx1)
    convert this using 1; ring
  have b10 : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
  obtain ⟨sf, sv⟩ := mulM_exact (m := .nearest) hx hf (le_big (k := 10) (by norm_num) (by
    rw [hv, b10, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hxa]))
    (by rw [hv]; exact hgr)
  rw [hv] at sv
  set s := ExecFloat.Binary.mul x (f64w wHalf) .nearest with hs
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK .nearest sf (by
    rw [sv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hxa])
  rw [sv] at Ee
  set W := Real.exp (val x * (1 / 2)) with hW
  set E := Exp.expE T512 .nearest s
  have hWW : W * W = Real.exp (val x) := by rw [hW, ← Real.exp_add]; congr 1; ring
  have hWl : (1 : ℝ) / 2 ^ 600 ≤ W := by
    have h3 := Real.exp_one_lt_d9
    have e : Real.exp 380 = Real.exp 1 ^ 380 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 1 ^ 380 ≤ (2.72 : ℝ) ^ 380 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h3]) 380
    have h5 : Real.exp (-380) ≤ W := Real.exp_le_exp.2 (by linarith only [h1])
    refine le_trans ?_ h5
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
    rw [e]; exact h4.trans (by norm_num)
  have hWu : W ≤ 1 / 2 ^ 100 := by
    have h3 := Real.exp_one_gt_d9
    have e : Real.exp 344 = Real.exp 1 ^ 344 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2 : ℝ) ^ 344 ≤ Real.exp 1 ^ 344 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h3]) 344
    have h5 : W ≤ Real.exp (-344) := Real.exp_le_exp.2 (by linarith only [h2])
    refine h5.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [e]; exact le_trans (by norm_num) h4
  have hEa : |val E| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val E) W
    rw [abs_of_pos (Real.exp_pos _)] at this
    have h6 : W ≤ 1 / 2 := hWu.trans (by norm_num)
    linarith only [this, Ee, h6, (Real.exp_pos (val x * (1 / 2)) : 0 < W)]
  have hxE : |val x * val E| ≤ 760 := by
    rw [abs_mul]; have := mul_le_mul hxa hEa (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨tf, tv⟩ := mulM_spec (m := .nearest) hx Ef (le_big (k := 10) (by norm_num) (by
    rw [b10]; linarith only [hxE]))
  have te := round_err (val x * val E)
  rw [← tv] at te
  set t := ExecFloat.Binary.mul x E .nearest
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 := by norm_num [η]
  have hta : |val t| ≤ 1000 := by
    have := abs_sub_abs_le_abs_sub (val t) (val x * val E)
    rw [hu] at te; linarith only [this, te, hxE, hη]
  have htE : |val t * val E| ≤ 1000 := by
    rw [abs_mul]; have := mul_le_mul hta hEa (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨yf, yv⟩ := mulM_spec (m := .nearest) tf Ef (le_big (k := 10) (by norm_num) (by
    rw [b10]; linarith only [htE]))
  have ye := round_err (val t * val E)
  rw [← yv] at ye
  have hr := tail_real hWl hWu hx1 Ee te ye
  rw [hWW, ← silu_alt] at hr
  exact ⟨yf, to_ulp' hr⟩

/-! ## The ends -/

/-- Beyond `689`, `x` itself. -/
private theorem big_spec {x : ℝ} (h : 689 < x) : |x - silu x| ≤ 2 ^ (3 : ℤ) * ulp (silu x) := by
  refine to_ulp ?_
  have h1 : Real.exp (-x) ≤ 1 / 2 ^ 900 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (exp689.trans (Real.exp_le_exp.2 h.le))
  have h0 := Real.exp_pos (-x)
  have hD : 0 < 1 + Real.exp (-x) := by linarith only [h0]
  have hs : 0 < silu x := div_pos (by linarith only [h]) hD
  have e : x - silu x = silu x * Real.exp (-x) := by unfold silu; field_simp; ring
  have hη0 : 0 ≤ η := by norm_num [η]
  rw [e, abs_mul, abs_of_pos h0, abs_of_pos hs]
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 14 / 2 ^ 54)) hs.le
  linarith only [h2, hη0]

/-- Below `-760`, `|silu x| < 2^-1074`. -/
private theorem small_spec {x : ℝ} (h : x < -760) : |0 - silu x| ≤ 2 ^ (3 : ℤ) * ulp (silu x) := by
  have h2 := ulp64_ge_min (silu x)
  have h4 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  have h0 := Real.exp_pos x
  have hs : |silu x| ≤ -x * Real.exp x := by
    rw [silu_alt, abs_div, abs_mul, abs_of_neg (by linarith only [h]), abs_of_pos h0,
      abs_of_pos (by linarith only [h0]), div_le_iff₀ (by linarith only [h0])]
    have h5 : 0 ≤ -x * Real.exp x * Real.exp x := by
      have : 0 < -x := by linarith only [h]
      positivity
    linarith only [h5]
  -- `t·e^-t ≤ 760·e^-760` for `t ≥ 760`
  have h6 : -x * Real.exp x ≤ 760 * Real.exp (-760) := by
    have h7 : -x / 760 ≤ Real.exp (-x - 760) := by
      have := Real.add_one_le_exp (-x - 760)
      refine le_trans ?_ this
      rw [div_le_iff₀ (by norm_num)]; linarith only [h]
    have e : Real.exp (-760) = Real.exp (-x - 760) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    rw [div_le_iff₀ (by norm_num)] at h7; linarith only [h7]
  have h8 : 760 * Real.exp (-760) ≤ 2 ^ (-1074 : ℤ) := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 760 = Real.exp 1 ^ 760 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2.718 : ℝ) ^ 760 ≤ Real.exp 1 ^ 760 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) 760
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
    norm_num
  rw [zero_sub, abs_neg, h4]
  have h9 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-1074 : ℤ) = t at h2 h8 h9
  linarith only [h2, hs, h6, h8, h9]

/-- **`mathri_silu_p3` keeps its promise.** -/
theorem siluD_spec : SiluSpec64 (siluD T512 .nearest) 3 := by
  have hinf : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hlt := sp64_fin_lt hx
    have hax := sp64_absW x
    have hax' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := hax
    obtain ⟨-, -, ⟨f3, v3⟩, ⟨f4, v4⟩, ⟨f5, v5⟩⟩ := consts
    unfold siluD
    dsimp only
    rw [ite_eq_right (by rw [hinf, hax']; omega)]
    by_cases hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64
    · rw [ite_eq_left hz]
      have hv0 : val x = 0 := by
        have := congrArg BitVec.toNat hz
        rw [hax'] at this
        exact (val_word_sign x hx).2.2.2 this
      refine ⟨hx, ?_⟩
      rw [hv0, silu_zero, sub_zero, abs_zero]
      have := ulp64_ge_min 0
      have h9 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
      exact mul_nonneg (by positivity) (h9.le.trans this)
    rw [ite_eq_right hz]
    by_cases h1 : 689 < val x
    · rw [ite_eq_left ((lt_iff f3 hx).2 (by rw [v3]; exact h1))]
      exact ⟨hx, big_spec h1⟩
    rw [ite_eq_right (fun h => h1 (by have := (lt_iff f3 hx).1 h; rwa [v3] at this))]
    by_cases h2 : val x < -689
    · rw [ite_eq_left ((lt_iff hx f4).2 (by rw [v4]; exact h2))]
      by_cases h3 : val x < -760
      · rw [ite_eq_left ((lt_iff hx f5).2 (by rw [v5]; exact h3))]
        obtain ⟨f, v⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
        refine ⟨f, ?_⟩
        rw [v]; push_cast; exact small_spec h3
      · rw [ite_eq_right (fun h => h3 (by have := (lt_iff hx f5).1 h; rwa [v5] at this))]
        exact tail_spec hx (not_lt.1 h3) h2
    · rw [ite_eq_right (fun h => h2 (by have := (lt_iff hx f4).1 h; rwa [v4] at this))]
      push Not at h1 h2
      exact main_spec .nearest hx (abs_le.2 ⟨h2, h1⟩)
  · unfold siluD
    dsimp only
    have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    have hw := sp64_nan_word hx
    rw [ite_eq_left (by rw [hinf, hax]; omega)]
    decide
  · unfold siluD; simp +decide only
  · unfold siluD; simp +decide only
  · have hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have := sp64_absW x
      exact this.trans (by rw [sp64_zero hx h0]; rfl)
    unfold siluD
    dsimp only
    rw [ite_eq_right (by rw [hz]; decide), ite_eq_left hz]

end Mathri.Special.Silu.F64
