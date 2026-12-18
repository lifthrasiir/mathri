/-
The binary32 `log1p` `p0` programs (`log1pf_p0` with FMA and `log1pf_p0NoFma` without) are
faithful in every rounding mode with no axiom (`log1pfP0FnFma_faithful`, `log1pfP0FnNf_faithful`):

* `|x| < 2^-25`: `x` itself, within `x²` of `log(1 + x)`, less than an ulp (`tiny_faithful`);
* `2^-25 ≤ |x|` and `-1 < x`: the unified division-free kernel (`log1pfP0FmaM` / `log1pfP0NfM`),
  within `2^-28·|log(1 + x)|`, rounded to binary32 by `rndBF`.
-/
module

public import Mathri.Log1p.F32.P0.Fn
public import Mathri.Log1p.Spec
public import Mathri.Log1p.F32.Word
import Mathri.F32.EFT
import Mathri.Log1p.Real
import Mathri.F32.Grid
import Mathri.Sin.F32.P0.CW
import Mathri.Asinh.F32.Core

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nan32 nan32_isNaN wordOf)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

/-- A binary64 within `2^-28·|F|` of `F`, `|F| ≤ 2^7`, rounded by `rndBF m`: within an ulp. -/
theorem rndB_near (m : Mode) {K : Binary64} {F : ℝ} (hK : Fin64 K)
    (hb : |val K - F| ≤ |F| / 2 ^ 28) (hF : |F| ≤ 2 ^ 7) :
    F32.Fin32 (F32.rndBF m K) ∧ |F32.val (F32.rndBF m K) - F| ≤ F32.ulp F := by
  have hKa : |val K| ≤ 2 ^ 8 := by
    have := abs_sub_abs_le_abs_sub (val K) F
    linarith only [this, hb, hF]
  obtain ⟨f, hw⟩ := F32.rndBF_spec m hK (hKa.trans (by rw [F32.posMax_eq]; norm_num))
  have hu := F32.half_ulp_rel F
  have h1 : |F| / 2 ^ 28 ≤ 2 ^ (-25 : ℤ) * |F| := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; linarith only [abs_nonneg F]
  exact ⟨f, F32.faithful_of_le hw (hb.trans (h1.trans hu))⟩

/-- **`x` itself below `2^-25`.** -/
theorem tiny_faithful {x : ℝ} (ht : |x| < 1 / 2 ^ 25) :
    |x - Real.log (1 + x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (Real.log (1 + x)) := by
  rw [zpow_zero, one_mul]
  have hs := log1p_ser (x := x) (by linarith only [ht])
  set a := |x|
  have ha0 : 0 ≤ a := abs_nonneg x
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 25) := by nlinarith only [ht, ha0]
  have ha3 : a ^ 3 ≤ a * (1 / 2 ^ 50) := by
    have : a ^ 2 ≤ 1 / 2 ^ 50 := by nlinarith only [ht, ha0]
    nlinarith only [this, ha0]
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 75) := by
    have : a ^ 3 ≤ 1 / 2 ^ 75 := by
      have : a ^ 2 ≤ 1 / 2 ^ 50 := by nlinarith only [ht, ha0]
      nlinarith only [this, ha0, ht]
    nlinarith only [this, ha0]
  have hx2 : x ^ 2 = a ^ 2 := (sq_abs x).symm
  have hx3 : |x ^ 3| = a ^ 3 := by rw [abs_pow]
  have e3 := abs_le.1 (show |x ^ 3 / 3| ≤ a ^ 3 by
    rw [abs_div, hx3, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [pow_nonneg ha0 3])
  have hd : |x - Real.log (1 + x)| ≤ a * (1 / 2 ^ 26 + 1 / 2 ^ 49) := by
    have := abs_le.1 hs
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, e3.1, e3.2, hx2, ha2, ha3, ha4]
  have hF : a * (1 - 1 / 2 ^ 25) ≤ |Real.log (1 + x)| := by
    have := abs_sub_abs_le_abs_sub x (Real.log (1 + x))
    have hax : |x| = a := rfl
    linarith only [this, hd, hax, ha0]
  have hu := F32.half_ulp_rel (Real.log (1 + x))
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hu
  nlinarith only [hu, hF, hd, ha0]

/-! ## Shared constants and polynomial error for `p0` -/

private theorem third_spec : Fin64 (f64w wThird) ∧ |val (f64w wThird) - 1 / 3| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wThird) (q := 6004799503160661 / 18014398509481984)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; norm_num [abs_le]

private theorem mhalf_spec : Fin64 (f64w wMHalfP0) ∧ val (f64w wMHalfP0) = -(1 / 2) := by
  obtain ⟨f, v⟩ := of_decodes (w := wMHalfP0) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem mquart_spec : Fin64 (f64w wMQuartP0) ∧ val (f64w wMQuartP0) = -(1 / 4) := by
  obtain ⟨f, v⟩ := of_decodes (w := wMQuartP0) (q := -1 / 4) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- Degree-4 Taylor bound for `log(1 + r)` on `|r| ≤ 1/255`. -/
private theorem log1p_deg4 {r : ℝ} (hr : |r| ≤ 1 / 255) :
    |(r + r * r * (-1 / 2 + r * (1 / 3) + r * r * (-1 / 4))) - Real.log (1 + r)| ≤
      |r| / 2 ^ 31 := by
  have ht := Real.abs_log_sub_add_sum_range_le (x := -r) (by rw [abs_neg]; linarith only [hr]) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at ht
  push_cast at ht
  have heq : (r + r * r * (-1 / 2 + r * (1 / 3) + r * r * (-1 / 4))) - Real.log (1 + r) =
      -(((0 : ℝ) + (-r) ^ (0 + 1) / (0 + 1) + (-r) ^ (1 + 1) / (1 + 1) +
        (-r) ^ (2 + 1) / (2 + 1) + (-r) ^ (3 + 1) / (3 + 1)) + Real.log (1 + r)) := by ring
  rw [heq, abs_neg]
  refine ht.trans ?_
  have hr0 := abs_nonneg r
  rw [div_le_iff₀ (by linarith only [hr])]
  have h4 : |r| ^ 4 ≤ (1 / 255) ^ 4 := pow_le_pow_left₀ hr0 hr 4
  have h5 : |r| ^ 5 = |r| * |r| ^ 4 := by ring
  rw [h5]
  have hc : (1 / 255 : ℝ) ^ 4 ≤ (1 - 1 / 255) / 2 ^ 31 := by norm_num
  have hle : |r| * |r| ^ 4 ≤ |r| * ((1 - 1 / 255) / 2 ^ 31) :=
    mul_le_mul_of_nonneg_left (h4.trans hc) hr0
  nlinarith only [hle, hr, hr0]

/-- `log(1 + r)` Lipschitz on `|r|, |ρ| ≤ 1/255`. -/
private theorem log1p_lip255 {a b : ℝ} (ha : |a| ≤ 1 / 255) (hb : |b| ≤ 1 / 255) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ 102 / 100 * |a - b| := by
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  have h1a : 0 < 1 + a := by linarith only [ha'.1]
  have h1b : 0 < 1 + b := by linarith only [hb'.1]
  set δ := (a - b) / (1 + b)
  have hδ : |δ| ≤ 1 / 127 := by
    rw [show δ = (a - b) / (1 + b) from rfl, abs_div, abs_of_pos h1b, div_le_iff₀ h1b]
    have : |a - b| ≤ 2 / 255 := by
      have := abs_sub_le a 0 b; rw [sub_zero, zero_sub, abs_neg] at this; linarith only [this, ha, hb]
    linarith only [this, hb'.1]
  have hdiv : (1 + a) / (1 + b) = 1 + δ := by
    rw [show δ = (a - b) / (1 + b) from rfl]; field_simp; ring
  rw [← Real.log_div h1a.ne' h1b.ne', hdiv]
  have hser := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith only [hδ]) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
    sub_neg_eq_add] at hser
  have h2 : |Real.log (1 + δ) - δ| ≤ |δ| ^ 2 / (1 - |δ|) := by
    rwa [show -δ + Real.log (1 + δ) = Real.log (1 + δ) - δ by ring] at hser
  have h3 : |Real.log (1 + δ)| ≤ |δ| + |δ| ^ 2 / (1 - |δ|) := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + δ)) δ; linarith only [this, h2]
  have h4 : |δ| ^ 2 / (1 - |δ|) ≤ |δ| / 126 := by
    rw [div_le_iff₀ (by linarith only [hδ])]
    have hδ0 := abs_nonneg δ; nlinarith only [hδ, hδ0]
  have h5 : |δ| ≤ 255 / 254 * |a - b| := by
    rw [show δ = (a - b) / (1 + b) from rfl, abs_div, abs_of_pos h1b, div_le_iff₀ h1b]
    have := abs_nonneg (a - b); nlinarith only [hb'.1, this]
  linarith only [h3, h4, h5, abs_nonneg (a - b)]

/-- FMA polynomial `s` error on `|r| ≤ 1/255`. -/
private theorem p0_s_fma (m : Mode) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 255) :
    let r2 := mul64M m r r
    let p1 := fma64M m r (f64w wThird) (f64w wMHalfP0)
    let p2 := fma64M m r2 (f64w wMQuartP0) p1
    let s := fma64M m r2 p2 r
    Fin64 s ∧ |val s - Real.log (1 + val r)| ≤ 11 / 10 * |val r| / 2 ^ 31 + 1 / 2 ^ 990 ∧
      |val s| ≤ 102 / 100 * |val r| + 1 / 2 ^ 990 := by
  intro r2 p1 p2 s
  obtain ⟨fc, ec⟩ := third_spec
  obtain ⟨fh, vh⟩ := mhalf_spec
  obtain ⟨fq, vq⟩ := mquart_spec
  set R := val r
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hc : |val (f64w wThird)| ≤ 34 / 100 := by
    have := abs_le.1 ec; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hRR : |R * R| ≤ 1 / 255 * (1 / 255) := pm hr hr
  have hsq : |R * R| = |R| * |R| := abs_mul R R
  have hsq1 : |R| * |R| ≤ |R| / 255 := by
    have := mul_le_mul_of_nonneg_left hr hR0; linarith only [this]
  -- `r2 = r * r`
  obtain ⟨fr2, er2, br2⟩ := mulS m fr fr (S := |R| * |R|) (le_of_eq hsq) (by linarith only [hRR, hsq])
  -- `p1 = fma(r, c3, -1/2)`
  obtain ⟨fp1, ep1, -⟩ := rm_fma m fr fc fh hr hc (C := 1) (by rw [vh]; norm_num) (by norm_num)
  have hp1_ex : |R * val (f64w wThird) + val (f64w wMHalfP0)| ≤ 51 / 100 := by
    rw [vh]
    have hrc : |R * val (f64w wThird)| ≤ 1 / 255 * (34 / 100) := pm hr hc
    have := abs_add_le (R * val (f64w wThird)) (-(1 / 2))
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [this, hrc]
  have ep1' : |val p1 - (-1 / 2 + R * (1 / 3))| ≤ 2 / 2 ^ 52 := by
    have h1 : |val p1 - (R * val (f64w wThird) + val (f64w wMHalfP0))| ≤ 1 / 2 ^ 52 := by
      have hu' : 2 * F64.u = 1 / 2 ^ 52 := by norm_num
      have hη' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
      rw [hu'] at ep1; linarith only [ep1, hp1_ex, hη']
    have h2 : |(R * val (f64w wThird) + val (f64w wMHalfP0)) - (-1 / 2 + R * (1 / 3))| ≤ 1 / 2 ^ 54 := by
      rw [vh, show R * val (f64w wThird) + -(1 / 2) - (-1 / 2 + R * (1 / 3)) =
        R * (val (f64w wThird) - 1 / 3) by ring, abs_mul]
      calc |R| * |val (f64w wThird) - 1 / 3| ≤ 1 * (1 / 2 ^ 54) :=
            mul_le_mul (hr.trans (by norm_num)) ec (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 54 := by ring
    have t := abs_sub_le (val p1) (R * val (f64w wThird) + val (f64w wMHalfP0)) (-1 / 2 + R * (1 / 3))
    linarith only [t, h1, h2]
  have bp1 : |val p1| ≤ 52 / 100 := by
    have := abs_le_of_sub ep1'
    have h3 : |-1 / 2 + R * (1 / 3)| ≤ 51 / 100 := by
      have a := abs_le.1 hr; rw [abs_le]; constructor <;> linarith only [a.1, a.2]
    linarith only [this, h3]
  -- `p2 = fma(r2, -1/4, p1)`
  have br2' : |val r2| ≤ 1 / 2 ^ 15 := by linarith only [br2, hRR, hsq]
  obtain ⟨fp2, ep2, -⟩ := rm_fma m fr2 fq fp1 br2' (B := 1) (by rw [vq]; norm_num) bp1 (by norm_num)
  have ep2' : |val p2 - (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| ≤ 4 / 2 ^ 52 := by
    have hp2b : |val r2 * val (f64w wMQuartP0) + val p1| ≤ 53 / 100 := by
      rw [vq]
      have := abs_add_le (val r2 * -(1 / 4)) (val p1)
      have h1 : |val r2 * -(1 / 4)| ≤ 1 / 2 ^ 15 * (1 / 4) := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        exact mul_le_mul_of_nonneg_right br2' (by norm_num)
      linarith only [this, h1, bp1]
    have h1 : |val p2 - (val r2 * val (f64w wMQuartP0) + val p1)| ≤ 1 / 2 ^ 52 := by
      have hu' : 2 * F64.u = 1 / 2 ^ 52 := by norm_num
      have hη' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
      rw [hu'] at ep2; linarith only [ep2, hp2b, hη']
    have h2 : |val r2 * val (f64w wMQuartP0) - R * R * (-1 / 4)| ≤ 1 / 2 ^ 54 := by
      rw [vq, show val r2 * -(1 / 4) - R * R * (-1 / 4) = (val r2 - R * R) * (-(1 / 4)) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith only [er2, hRR, hsq]
    have h3 : |(val r2 * val (f64w wMQuartP0) + val p1) - (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| ≤
        3 / 2 ^ 52 := by
      rw [show (val r2 * val (f64w wMQuartP0) + val p1) - (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)) =
        (val r2 * val (f64w wMQuartP0) - R * R * (-1 / 4)) + (val p1 - (-1 / 2 + R * (1 / 3))) by ring]
      have := abs_add_le (val r2 * val (f64w wMQuartP0) - R * R * (-1 / 4)) (val p1 - (-1 / 2 + R * (1 / 3)))
      linarith only [this, h2, ep1']
    have t := abs_sub_le (val p2) (val r2 * val (f64w wMQuartP0) + val p1)
      (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))
    linarith only [t, h1, h3]
  have bp2 : |val p2| ≤ 53 / 100 := by
    have := abs_le_of_sub ep2'
    have h3 : |-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)| ≤ 52 / 100 := by
      have a := abs_le.1 hr; have b := abs_le.1 (show |R * R| ≤ 1 / 2 ^ 15 by linarith only [hRR])
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
    linarith only [this, h3]
  -- `s = fma(r2, p2, r)`
  obtain ⟨fs, es, -⟩ := rm_fma m fr2 fp2 fr br2' bp2 hr (by norm_num)
  have hP0 : |val r2 * val p2 + R| ≤ 101 / 100 * |R| + 1 / 2 ^ 995 := by
    have := abs_add_le (val r2 * val p2) R
    have h1 : |val r2 * val p2| ≤ (|R| * |R| + |R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000) * (53 / 100) := by
      rw [abs_mul]; exact mul_le_mul br2 bp2 (abs_nonneg _) (by positivity)
    linarith only [this, h1, hsq1, hR0]
  have es1 : |val s - (val r2 * val p2 + R)| ≤ 2 * |R| / 2 ^ 52 + 1 / 2 ^ 995 := by
    have hu' : 2 * F64.u = 1 / 2 ^ 52 := by norm_num
    have hη' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
    rw [hu'] at es; linarith only [es, hP0, hR0, hη']
  have hdiff : |val r2 * val p2 - R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| ≤
      2 * |R| / 2 ^ 52 + 1 / 2 ^ 995 := by
    have e1 : |val r2 - R * R| ≤ |R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000 := er2
    have hm := err_mul e1 ep2' (le_of_eq hsq) bp2
    linarith only [hm, hsq1, hR0]
  have hdeg4 := log1p_deg4 hr
  refine ⟨fs, ?_, ?_⟩
  · have t1 := abs_sub_le (val s) (val r2 * val p2 + R)
      (R + R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)))
    have e1 : |val r2 * val p2 + R - (R + R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)))| =
        |val r2 * val p2 - R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| := by congr 1; ring
    rw [e1] at t1
    have t2 := abs_sub_le (val s) (R + R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)))
      (Real.log (1 + R))
    linarith only [t1, t2, es1, hdiff, hdeg4, hR0]
  · have := abs_le_of_sub es1; linarith only [this, hP0, hR0]

/-- FMA-free polynomial `s` error on `|r| ≤ 1/255`. -/
private theorem p0_s_nf (m : Mode) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 255) :
    let r2 := mul64M m r r
    let p1 := add64M m (f64w wMHalfP0) (mul64M m r (f64w wThird))
    let p2 := add64M m p1 (mul64M m r2 (f64w wMQuartP0))
    let s := add64M m r (mul64M m r2 p2)
    Fin64 s ∧ |val s - Real.log (1 + val r)| ≤ 11 / 10 * |val r| / 2 ^ 31 + 1 / 2 ^ 990 ∧
      |val s| ≤ 102 / 100 * |val r| + 1 / 2 ^ 990 := by
  intro r2 p1 p2 s
  obtain ⟨fc, ec⟩ := third_spec
  obtain ⟨fh, vh⟩ := mhalf_spec
  obtain ⟨fq, vq⟩ := mquart_spec
  set R := val r
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hc : |val (f64w wThird)| ≤ 34 / 100 := by
    have := abs_le.1 ec; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hRR : |R * R| ≤ 1 / 255 * (1 / 255) := pm hr hr
  have hsq : |R * R| = |R| * |R| := abs_mul R R
  have hsq1 : |R| * |R| ≤ |R| / 255 := by
    have := mul_le_mul_of_nonneg_left hr hR0; linarith only [this]
  obtain ⟨fr2, er2, br2⟩ := mulS m fr fr (S := |R| * |R|) (le_of_eq hsq) (by linarith only [hRR, hsq])
  have br2' : |val r2| ≤ 1 / 2 ^ 15 := by linarith only [br2, hRR, hsq]
  -- `p1`
  obtain ⟨fm1, em1, bm1⟩ := mulS m fr fc (S := 1 / 255 * (34 / 100)) (pm hr hc) (by norm_num)
  have hp10 : |val (f64w wMHalfP0) + val (mul64M m r (f64w wThird))| ≤ 51 / 100 := by
    rw [vh]; have := abs_add_le (-(1 / 2)) (val (mul64M m r (f64w wThird)))
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith only [this, bm1]
  obtain ⟨fp1, ep1, bp1⟩ := addS m fh fm1 hp10 (by norm_num)
  have ep1' : |val p1 - (-1 / 2 + R * (1 / 3))| ≤ 3 / 2 ^ 52 := by
    have hrc : |R * val (f64w wThird) - R * (1 / 3)| ≤ 1 / 2 ^ 54 := by
      rw [show R * val (f64w wThird) - R * (1 / 3) = R * (val (f64w wThird) - 1 / 3) by ring, abs_mul]
      calc |R| * |val (f64w wThird) - 1 / 3| ≤ 1 * (1 / 2 ^ 54) :=
            mul_le_mul (hr.trans (by norm_num)) ec (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 54 := by ring
    have t1 := abs_sub_le (val p1) (val (f64w wMHalfP0) + val (mul64M m r (f64w wThird)))
      (-1 / 2 + R * val (f64w wThird))
    have e1 : |val (f64w wMHalfP0) + val (mul64M m r (f64w wThird)) - (-1 / 2 + R * val (f64w wThird))| =
        |val (mul64M m r (f64w wThird)) - R * val (f64w wThird)| := by rw [vh]; congr 1; ring
    rw [e1] at t1
    have t2 := abs_sub_le (val p1) (-1 / 2 + R * val (f64w wThird)) (-1 / 2 + R * (1 / 3))
    have e2 : |-1 / 2 + R * val (f64w wThird) - (-1 / 2 + R * (1 / 3))| =
        |R * val (f64w wThird) - R * (1 / 3)| := by congr 1; ring
    rw [e2] at t2
    linarith only [t1, t2, ep1, em1, hrc]
  have bp1' : |val p1| ≤ 52 / 100 := by linarith only [bp1]
  -- `p2`
  obtain ⟨fm2, em2, bm2⟩ := mulS m fr2 fq (S := 1 / 2 ^ 15 * (1 / 4))
    (pm br2' (by rw [vq]; norm_num)) (by norm_num)
  have hp20 : |val p1 + val (mul64M m r2 (f64w wMQuartP0))| ≤ 53 / 100 := by
    have := abs_add_le (val p1) (val (mul64M m r2 (f64w wMQuartP0))); linarith only [this, bp1', bm2]
  obtain ⟨fp2, ep2, bp2⟩ := addS m fp1 fm2 hp20 (by norm_num)
  have ep2' : |val p2 - (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| ≤ 6 / 2 ^ 52 := by
    have h1 : |val r2 * val (f64w wMQuartP0) - R * R * (-1 / 4)| ≤ 1 / 2 ^ 54 := by
      rw [vq, show val r2 * -(1 / 4) - R * R * (-1 / 4) = (val r2 - R * R) * (-(1 / 4)) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith only [er2, hRR, hsq]
    have t0 := abs_sub_le (val (mul64M m r2 (f64w wMQuartP0))) (val r2 * val (f64w wMQuartP0))
      (R * R * (-1 / 4))
    have t1 := abs_sub_le (val p2) (val p1 + val (mul64M m r2 (f64w wMQuartP0)))
      (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))
    have e1 : |val p1 + val (mul64M m r2 (f64w wMQuartP0)) -
        (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| ≤
        |val p1 - (-1 / 2 + R * (1 / 3))| +
        |val (mul64M m r2 (f64w wMQuartP0)) - R * R * (-1 / 4)| := by
      rw [show val p1 + val (mul64M m r2 (f64w wMQuartP0)) - (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)) =
        (val p1 - (-1 / 2 + R * (1 / 3))) + (val (mul64M m r2 (f64w wMQuartP0)) - R * R * (-1 / 4)) by ring]
      exact abs_add_le _ _
    linarith only [t0, t1, e1, ep2, ep1', em2, h1]
  have bp2' : |val p2| ≤ 54 / 100 := by linarith only [bp2]
  -- `q = r2 * p2`, `s = r + q`
  obtain ⟨fq', eq', bq'⟩ := mulS m fr2 fp2
    (S := (|R| * |R| + |R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000) * (54 / 100))
    (pm br2 bp2') (by linarith only [hRR, hsq])
  have hRq : |R + val (mul64M m r2 p2)| ≤ 101 / 100 * |R| + 1 / 2 ^ 995 := by
    have := abs_add_le R (val (mul64M m r2 p2)); linarith only [this, bq', hsq1, hR0]
  obtain ⟨fs, es, bs⟩ := addS m fr fq' hRq (by linarith only [hr])
  have hdiff : |val r2 * val p2 - R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| ≤
      2 * |R| / 2 ^ 52 + 1 / 2 ^ 995 := by
    have hm := err_mul er2 ep2' (le_of_eq hsq) bp2'
    linarith only [hm, hsq1, hR0]
  have hdeg4 := log1p_deg4 hr
  refine ⟨fs, ?_, ?_⟩
  · have t1 := abs_sub_le (val s) (R + val (mul64M m r2 p2))
      (R + val r2 * val p2)
    have e1 : |R + val (mul64M m r2 p2) - (R + val r2 * val p2)| =
        |val (mul64M m r2 p2) - val r2 * val p2| := by congr 1; ring
    rw [e1] at t1
    have t2 := abs_sub_le (val s) (R + val r2 * val p2)
      (R + R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)))
    have e2 : |R + val r2 * val p2 - (R + R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)))| =
        |val r2 * val p2 - R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4))| := by congr 1; ring
    rw [e2] at t2
    have t3 := abs_sub_le (val s) (R + R * R * (-1 / 2 + R * (1 / 3) + R * R * (-1 / 4)))
      (Real.log (1 + R))
    linarith only [t1, t2, t3, es, eq', hdiff, hdeg4, hsq1, hR0]
  · linarith only [bs, hR0]

/-- Combine `A ≈ e * log 2 + log t_j` and `s ≈ log(1 + ρ)` into `y = A + s ≈ log(1 + x)`. -/
private theorem p0_combine (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) {x : Binary32} (hx : F32.Fin32 x)
    (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (h1 : -1 < F32.val x)
    {A s : Binary64} {e : ℤ} {j : ℕ} {ρ : ℝ}
    (he1 : -24 ≤ e) (he2 : e ≤ 129) (hj : j < 128)
    (hvz : val (lpZ m x) = (2 : ℝ) ^ e * (1 + (j : ℝ) / 128) * (1 + ρ))
    (hρ : |ρ| ≤ 1 / 256)
    (hsep : e ≠ 0 ∨ j ≠ 0 → 1 / 513 ≤ |Real.log (val (lpZ m x))|)
    (hlogz : |Real.log (val (lpZ m x)) - Real.log (1 + F32.val x)| ≤
      |Real.log (1 + F32.val x)| / 2 ^ 56)
    (hexz : F32.val x < 2 ^ 52 → val (lpZ m x) = 1 + F32.val x)
    (fA : Fin64 A)
    (eA : |val A - ((e : ℝ) * val (f64w W.wL2H) +
        val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64))| ≤
      (if e = 0 ∧ j = 0 then 1 / 2 ^ 1000 else 130 / 2 ^ 52 + 1 / 2 ^ 1000))
    (fs : Fin64 s)
    (es : |val s - Real.log (1 + ρ)| ≤ 6 / 10 * |ρ| / 2 ^ 30 + 1 / 2 ^ 985)
    (bs : |val s| ≤ 103 / 100 * |ρ| + 1 / 2 ^ 985) :
    Fin64 (add64M m A s) ∧
      |val (add64M m A s) - Real.log (1 + F32.val x)| ≤ |Real.log (1 + F32.val x)| / 2 ^ 28 ∧
      |Real.log (1 + F32.val x)| ≤ 2 ^ 7 := by
  obtain ⟨-, -, -, h2H, h2L, h2E⟩ := hF.l2
  obtain ⟨-, -, -, E⟩ := hF.tab j hj
  set Lz := Real.log (val (lpZ m x))
  set Lx := Real.log (1 + F32.val x)
  have hLx_le : |Lx| ≤ 2 ^ 7 := by
    have hm := F32.abs_val_le_max hx
    have hM : F32.maxR ≤ 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have hg := gt_neg_one hx h1
    rcases le_or_gt 0 (F32.val x) with hp | hn
    · have hl := log_le_100 hp (by rw [abs_of_nonneg hp] at hm; linarith only [hm, hM])
      rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hp]))]; linarith only [hl]
    · have h1p : 0 < 1 + F32.val x := by linarith only [h1]
      have hln : Lx ≤ 0 := Real.log_nonpos h1p.le (by linarith only [hn])
      have h24 : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 + F32.val x := by
        rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; linarith only [hg]
      have hl := Real.log_le_log (by positivity) h24
      rw [Real.log_zpow] at hl
      have hl2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      rw [abs_of_nonpos hln]; push_cast at hl; linarith only [hl, hl2]
  have hLz_split : Lz = (e : ℝ) * Real.log 2 + Real.log (1 + (j : ℝ) / 128) + Real.log (1 + ρ) := by
    have h1j : (0 : ℝ) < 1 + (j : ℝ) / 128 := by positivity
    have h1ρ : 0 < 1 + ρ := by have := (abs_le.1 hρ).1; linarith only [this]
    have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    rw [show Lz = Real.log (val (lpZ m x)) from rfl, hvz, Real.log_mul (mul_pos h2e h1j).ne' h1ρ.ne',
      Real.log_mul h2e.ne' h1j.ne', Real.log_zpow]
  have he_abs : |(e : ℝ)| ≤ 129 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  set l2h := val (f64w W.wL2H)
  set lh := val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64)
  have hAb : |val A| ≤ 132 := by
    have h1' : |(e : ℝ) * l2h + lh| ≤ 130 := by
      have := abs_add_le ((e : ℝ) * l2h) lh
      have hm : |(e : ℝ) * l2h| ≤ 129 * 1 := by
        rw [abs_mul]; exact mul_le_mul he_abs h2H (abs_nonneg _) (by norm_num)
      linarith only [this, hm, E.lhB]
    have h2' := abs_le_of_sub eA
    split_ifs at h2' <;> linarith only [h1', h2']
  have hAs_bd : |val A + val s| ≤ 135 := by
    have := abs_add_le (val A) (val s); linarith only [this, hAb, bs, hρ]
  obtain ⟨fy, ey, -⟩ := addS m fA fs (S := |val A + val s|) le_rfl (by linarith only [hAs_bd])
  refine ⟨fy, ?_, hLx_le⟩
  have hLz_err : |val (add64M m A s) - Lz| ≤ |Lz| / 2 ^ 29 := by
    by_cases h00 : e = 0 ∧ j = 0
    · obtain ⟨he0, hj0⟩ := h00
      obtain ⟨-, hlh0, -⟩ := E.zero hj0
      have hA0 : |val A| ≤ 1 / 2 ^ 1000 := by
        simp only [he0, hj0, and_self, ↓reduceIte, Int.cast_zero, zero_mul, zero_add] at eA
        rwa [hlh0, sub_zero] at eA
      have hLz_eq : Lz = Real.log (1 + ρ) := by
        rw [hLz_split, he0, hj0]; simp
      have hρ_ge : 1 / 2 ^ 25 ≤ |ρ| := by
        have hlt52 : F32.val x < 2 ^ 52 := by
          by_contra hc; push Not at hc
          have h52 : (2 : ℝ) ^ 52 ≤ 1 + F32.val x := by linarith only [hc]
          have hlo : (2 : ℝ) ^ 52 ≤ val (lpZ m x) := by
            have := abs_le.1 hlogz
            have h1 : Real.log ((2 : ℝ) ^ 52) ≤ Lx := Real.log_le_log (by positivity) h52
            rw [Real.log_pow] at h1
            have hl2 : (693 / 1000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
            have hLxpos : 36 ≤ Lx := by push_cast at h1; linarith only [h1, hl2]
            have hLzpos : 35 ≤ Lz := by
              rw [abs_of_nonneg (by linarith only [hLxpos])] at this; linarith only [this.1, hLxpos]
            have hLz_hi : Lz ≤ 1 := by
              rw [hLz_eq]; have := Real.log_le_sub_one_of_pos (show 0 < 1 + ρ by
                have := (abs_le.1 hρ).1; linarith only [this])
              have := (abs_le.1 hρ).2; linarith only [this, ‹Real.log (1 + ρ) ≤ 1 + ρ - 1›]
            linarith only [hLzpos, hLz_hi]
          have hzv : val (lpZ m x) = 1 + ρ := by rw [hvz, he0, hj0]; norm_num
          have := (abs_le.1 hρ).2; linarith only [hlo, hzv, this]
        have hzv : 1 + F32.val x = 1 + ρ := by rw [← hexz hlt52, hvz, he0, hj0]; norm_num
        have : ρ = F32.val x := by linarith only [hzv]
        rwa [this]
      have hLz_ge : 9 / 10 * |ρ| ≤ |Lz| := by
        rw [hLz_eq]
        have := log1p_deg4 (hρ.trans (by norm_num))
        have h1 : |ρ + ρ * ρ * (-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4))| ≥ |ρ| * (99 / 100) := by
          have ha := abs_le.1 hρ
          have hq : |ρ * (-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4))| ≤ 1 / 100 := by
            have h2 : |-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4)| ≤ 1 := by
              have hrr : |ρ * ρ| ≤ 1 / 256 := by
                have := pm hρ hρ; linarith only [this]
              have hr2 := abs_le.1 hrr
              rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hr2.1, hr2.2]
            rw [abs_mul]; exact (mul_le_mul hρ h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have e' : ρ + ρ * ρ * (-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4)) =
              ρ * (1 + ρ * (-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4))) := by ring
          rw [e', abs_mul]
          have hge : 99 / 100 ≤ |1 + ρ * (-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4))| := by
            have := (abs_le.1 hq).1; linarith only [this, le_abs_self (1 + ρ * (-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4)))]
          exact mul_le_mul_of_nonneg_left hge (abs_nonneg ρ)
        have t := abs_sub_abs_le_abs_sub (ρ + ρ * ρ * (-1 / 2 + ρ * (1 / 3) + ρ * ρ * (-1 / 4)))
          (Real.log (1 + ρ))
        linarith only [t, this, h1, abs_nonneg ρ]
      have hAs_small : |val A + val s| ≤ 104 / 100 * |ρ| + 1 / 2 ^ 984 := by
        have := abs_add_le (val A) (val s); linarith only [this, hA0, bs, abs_nonneg ρ]
      have hη : (1 : ℝ) / 2 ^ 980 ≤ |ρ| / 2 ^ 900 := by
        rw [le_div_iff₀ (by norm_num)]; linarith only [hρ_ge]
      have t := abs_sub_le (val (add64M m A s)) (val A + val s) Lz
      have e1 : |val A + val s - Lz| ≤ |val A| + |val s - Real.log (1 + ρ)| := by
        rw [hLz_eq, show val A + val s - Real.log (1 + ρ) = val A + (val s - Real.log (1 + ρ)) by ring]
        exact abs_add_le _ _
      have ey' : |val (add64M m A s) - (val A + val s)| ≤
          (104 / 100 * |ρ| + 1 / 2 ^ 984) / 2 ^ 52 + 1 / 2 ^ 1000 := by
        have : |val A + val s| / 2 ^ 52 ≤ (104 / 100 * |ρ| + 1 / 2 ^ 984) / 2 ^ 52 :=
          div_le_div_of_nonneg_right hAs_small (by norm_num)
        linarith only [ey, this]
      linarith only [t, e1, ey', hA0, es, hLz_ge, hη, abs_nonneg ρ]
    · have hne : e ≠ 0 ∨ j ≠ 0 := by tauto
      have hLz_ge : 1 / 513 ≤ |Lz| := hsep hne
      have hA_err : |val A - ((e : ℝ) * l2h + lh)| ≤ 130 / 2 ^ 52 + 1 / 2 ^ 1000 := by
        simpa [h00] using eA
      have hl2_err : |l2h - Real.log 2| ≤ 1 / 2 ^ 44 + 1 / 2 ^ 80 := by
        have t := abs_sub_le l2h (l2h + val (f64w W.wL2L)) (Real.log 2)
        have : |l2h - (l2h + val (f64w W.wL2L))| = |val (f64w W.wL2L)| := by
          rw [show l2h - (l2h + val (f64w W.wL2L)) = -val (f64w W.wL2L) by ring, abs_neg]
        rw [this] at t; linarith only [t, h2L, h2E]
      have hlh_err : |lh - Real.log (1 + (j : ℝ) / 128)| ≤ 1 / 2 ^ 44 + 1 / 2 ^ 80 := by
        set ll := val (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat : Binary64)
        have t := abs_sub_le lh (lh + ll) (Real.log (1 + (j : ℝ) / 128))
        have : |lh - (lh + ll)| = |ll| := by rw [show lh - (lh + ll) = -ll by ring, abs_neg]
        rw [this] at t; linarith only [t, E.llB, E.logE]
      have ey' : |val (add64M m A s) - (val A + val s)| ≤ 135 / 2 ^ 52 + 1 / 2 ^ 1000 := by
        have : |val A + val s| / 2 ^ 52 ≤ 135 / 2 ^ 52 := div_le_div_of_nonneg_right hAs_bd (by norm_num)
        linarith only [ey, this]
      have key : val A + val s - Lz =
          (val A - ((e : ℝ) * l2h + lh)) + (e : ℝ) * (l2h - Real.log 2) +
          (lh - Real.log (1 + (j : ℝ) / 128)) + (val s - Real.log (1 + ρ)) := by
        rw [hLz_split]; ring
      have t := abs_sub_le (val (add64M m A s)) (val A + val s) Lz
      by_cases heSmall : |e| ≤ 1
      · have he1' : |(e : ℝ)| ≤ 1 := by exact_mod_cast heSmall
        have hT1 : |(e : ℝ) * (l2h - Real.log 2)| ≤ 1 * (1 / 2 ^ 44 + 1 / 2 ^ 80) := by
          rw [abs_mul]; exact mul_le_mul he1' hl2_err (abs_nonneg _) (by norm_num)
        have hSum : |val A + val s - Lz| ≤ 130 / 2 ^ 52 + 1 / 2 ^ 1000 +
            2 * (1 / 2 ^ 44 + 1 / 2 ^ 80) + 6 / 10 * (1 / 256) / 2 ^ 30 + 1 / 2 ^ 985 := by
          rw [key]
          have a1 := abs_le.1 hA_err; have a2 := abs_le.1 hT1
          have a3 := abs_le.1 hlh_err; have a4 := abs_le.1 es
          rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hρ]
        linarith only [t, ey', hSum, hLz_ge]
      · have hLz_big : 1 / 2 ≤ |Lz| := by
          have hl2 : (693 / 1000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
          have hl2u : Real.log 2 < 694 / 1000 := Real.log_two_lt_d9.trans (by norm_num)
          have hlj0 : 0 ≤ Real.log (1 + (j : ℝ) / 128) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
          have hlj1 : Real.log (1 + (j : ℝ) / 128) ≤ Real.log 2 :=
            Real.log_le_log (by positivity) (by
              have : (j : ℝ) ≤ 127 := by exact_mod_cast (show j ≤ 127 by omega)
              linarith only [this])
          have hlρ : |Real.log (1 + ρ)| ≤ 1 / 100 := by
            have := log1p_lip255 (hρ.trans (by norm_num)) (by norm_num : |(0 : ℝ)| ≤ 1 / 255)
            simp only [add_zero, Real.log_one, sub_zero] at this
            linarith only [this, hρ]
          have haρ := abs_le.1 hlρ
          have hge2 : 2 ≤ e ∨ e ≤ -2 := by rw [abs_le] at heSmall; omega
          rcases hge2 with hp | hn
          · have hp' : (2 : ℝ) ≤ e := by exact_mod_cast hp
            have : 1 / 2 ≤ Lz := by rw [hLz_split]; nlinarith only [hp', hl2, hlj0, haρ.1]
            exact this.trans (le_abs_self _)
          · have hn' : (e : ℝ) ≤ -2 := by exact_mod_cast hn
            have : Lz ≤ -(1 / 2) := by rw [hLz_split]; nlinarith only [hn', hl2, hl2u, hlj1, haρ.2]
            rw [abs_of_nonpos (by linarith only [this])]; linarith only [this]
        have hT1 : |(e : ℝ) * (l2h - Real.log 2)| ≤ 129 * (1 / 2 ^ 44 + 1 / 2 ^ 80) := by
          rw [abs_mul]; exact mul_le_mul he_abs hl2_err (abs_nonneg _) (by norm_num)
        have hSum : |val A + val s - Lz| ≤ 130 / 2 ^ 52 + 1 / 2 ^ 1000 +
            130 * (1 / 2 ^ 44 + 1 / 2 ^ 80) + (1 / 256) / 2 ^ 30 + 1 / 2 ^ 985 := by
          rw [key]
          have a1 := abs_le.1 hA_err; have a2 := abs_le.1 hT1
          have a3 := abs_le.1 hlh_err; have a4 := abs_le.1 es
          rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hρ]
        linarith only [t, ey', hSum, hLz_big]
  -- Finally combine with `|Lz - Lx| ≤ |Lx| / 2^56`
  have hLz_le_Lx : |Lz| ≤ |Lx| + |Lx| / 2 ^ 56 := by
    have := abs_sub_abs_le_abs_sub Lz Lx; linarith only [this, hlogz]
  have t := abs_sub_le (val (add64M m A s)) Lz Lx
  linarith only [t, hLz_err, hlogz, hLz_le_Lx, abs_nonneg Lx]

/-- **The FMA `p0` kernel** on `2^-25 ≤ |x|` and `-1 < x`: within `2^-28·|log(1 + x)|`. -/
theorem log1pfP0Fma_ok (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) {x : Binary32} (hx : F32.Fin32 x)
    (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (h1 : -1 < F32.val x) :
    Fin64 (log1pfP0FmaM m W x) ∧
      |val (log1pfP0FmaM m W x) - Real.log (1 + F32.val x)| ≤ |Real.log (1 + F32.val x)| / 2 ^ 28 ∧
      |Real.log (1 + F32.val x)| ≤ 2 ^ 7 := by
  obtain ⟨fz, hlo, hhi, hexz, hlogz⟩ := lpZ_spec m hx h1 ht
  obtain ⟨e, j, ρ, he1, he2, hj, fkd, vkd, eLH, -, hvz, hρ, -, fr, er, hsep⟩ :=
    lpFastRed_spec m hF fz hlo hhi
  obtain ⟨f2H, -, -, h2H, -, -⟩ := hF.l2
  obtain ⟨-, fLH, -, E⟩ := hF.tab j hj
  set uz := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lpZ m x))
  set ur := lpUr uz
  set r := lpRed m W uz ur
  have hr : |val r| ≤ 1 / 255 := by
    have := abs_le_of_sub er; linarith only [this, hρ]
  obtain ⟨fs, esR, bsR⟩ := p0_s_fma m fr hr
  set s := fma64M m (mul64M m r r) (fma64M m (mul64M m r r) (f64w wMQuartP0)
      (fma64M m r (f64w wThird) (f64w wMHalfP0))) r
  have es : |val s - Real.log (1 + ρ)| ≤ 6 / 10 * |ρ| / 2 ^ 30 + 1 / 2 ^ 985 := by
    have hlip := log1p_lip255 hr (hρ.trans (by norm_num))
    have t := abs_sub_le (val s) (Real.log (1 + val r)) (Real.log (1 + ρ))
    have hRa : |val r| ≤ |ρ| + 16 / 10 * |ρ| / 2 ^ 52 + 1 / 2 ^ 1000 := by
      have := abs_le_of_sub er; linarith only [this]
    linarith only [t, esR, hlip, er, hRa, abs_nonneg ρ]
  have bs : |val s| ≤ 103 / 100 * |ρ| + 1 / 2 ^ 985 := by
    have hRa : |val r| ≤ |ρ| + 16 / 10 * |ρ| / 2 ^ 52 + 1 / 2 ^ 1000 := by
      have := abs_le_of_sub er; linarith only [this]
    linarith only [bsR, hRa, abs_nonneg ρ]
  -- `A = fma(kd, L2H, LH[j])`
  have he_abs : |(e : ℝ)| ≤ 129 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  obtain ⟨fA, eA0, -⟩ := rm_fma m fkd f2H fLH (A := 129) (by rw [vkd]; exact he_abs) h2H E.lhB (by norm_num)
  have eA : |val (fma64M m (lpKd m ur) (f64w W.wL2H) (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat)) -
      ((e : ℝ) * val (f64w W.wL2H) + val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64))| ≤
      (if e = 0 ∧ j = 0 then 1 / 2 ^ 1000 else 130 / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [vkd] at eA0
    have hu' : 2 * F64.u = 1 / 2 ^ 52 := by norm_num
    have hη' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
    rw [hu'] at eA0
    split_ifs with h00
    · obtain ⟨-, hlh0, -⟩ := E.zero h00.2
      rw [h00.1, hlh0] at eA0 ⊢
      simp only [Int.cast_zero, zero_mul, zero_add, abs_zero, mul_zero] at eA0 ⊢
      exact eA0.trans hη'
    · have h1' : |(e : ℝ) * val (f64w W.wL2H) + val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64)| ≤ 130 := by
        have := abs_add_le ((e : ℝ) * val (f64w W.wL2H)) (val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64))
        have hm : |(e : ℝ) * val (f64w W.wL2H)| ≤ 129 * 1 := by
          rw [abs_mul]; exact mul_le_mul he_abs h2H (abs_nonneg _) (by norm_num)
        linarith only [this, hm, E.lhB]
      have h1'' : 1 / 2 ^ 52 * |(e : ℝ) * val (f64w W.wL2H) +
          val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64)| ≤ 130 / 2 ^ 52 := by
        have := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
        linarith only [this]
      linarith only [eA0, h1'', hη']
  have hdef : log1pfP0FmaM m W x = add64M m
      (fma64M m (lpKd m ur) (f64w W.wL2H) (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat)) s := by
    unfold log1pfP0FmaM; dsimp only [lpUz]
    change add64M m (fma64M m (lpKd m ur) (f64w W.wL2H) (cpTab W.LH ur)) s = _
    rw [eLH]
  rw [hdef]
  exact p0_combine m hF hx ht h1 he1 he2 hj hvz hρ hsep hlogz hexz fA eA fs es bs

/-- **The FMA-free `p0` kernel** on `2^-25 ≤ |x|` and `-1 < x`: within `2^-28·|log(1 + x)|`. -/
theorem log1pfP0Nf_ok (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) {x : Binary32} (hx : F32.Fin32 x)
    (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (h1 : -1 < F32.val x) :
    Fin64 (log1pfP0NfM m W x) ∧
      |val (log1pfP0NfM m W x) - Real.log (1 + F32.val x)| ≤ |Real.log (1 + F32.val x)| / 2 ^ 28 ∧
      |Real.log (1 + F32.val x)| ≤ 2 ^ 7 := by
  obtain ⟨fz, hlo, hhi, hexz, hlogz⟩ := lpZ_spec m hx h1 ht
  obtain ⟨e, j, ρ, he1, he2, hj, fkd, vkd, eLH, -, hvz, hρ, -, fr, er, hsep⟩ :=
    lpFastRed_spec m hF fz hlo hhi
  obtain ⟨f2H, -, h2M, h2H, -, -⟩ := hF.l2
  obtain ⟨-, fLH, -, E⟩ := hF.tab j hj
  set uz := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lpZ m x))
  set ur := lpUr uz
  set r := lpRed m W uz ur
  have hr : |val r| ≤ 1 / 255 := by
    have := abs_le_of_sub er; linarith only [this, hρ]
  obtain ⟨fs, esR, bsR⟩ := p0_s_nf m fr hr
  set s := add64M m r (mul64M m (mul64M m r r)
      (add64M m (add64M m (f64w wMHalfP0) (mul64M m r (f64w wThird)))
        (mul64M m (mul64M m r r) (f64w wMQuartP0))))
  have es : |val s - Real.log (1 + ρ)| ≤ 6 / 10 * |ρ| / 2 ^ 30 + 1 / 2 ^ 985 := by
    have hlip := log1p_lip255 hr (hρ.trans (by norm_num))
    have t := abs_sub_le (val s) (Real.log (1 + val r)) (Real.log (1 + ρ))
    have hRa : |val r| ≤ |ρ| + 16 / 10 * |ρ| / 2 ^ 52 + 1 / 2 ^ 1000 := by
      have := abs_le_of_sub er; linarith only [this]
    linarith only [t, esR, hlip, er, hRa, abs_nonneg ρ]
  have bs : |val s| ≤ 103 / 100 * |ρ| + 1 / 2 ^ 985 := by
    have hRa : |val r| ≤ |ρ| + 16 / 10 * |ρ| / 2 ^ 52 + 1 / 2 ^ 1000 := by
      have := abs_le_of_sub er; linarith only [this]
    linarith only [bsR, hRa, abs_nonneg ρ]
  obtain ⟨fA, vA⟩ := lp_A_signed m fkd vkd he1 he2 f2H h2M h2H fLH E.lhM E.lhB
  have eA : |val (add64M m (mul64M m (lpKd m ur) (f64w W.wL2H))
      (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat)) -
      ((e : ℝ) * val (f64w W.wL2H) + val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64))| ≤
      (if e = 0 ∧ j = 0 then 1 / 2 ^ 1000 else 130 / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [vA, sub_self, abs_zero]; split_ifs <;> norm_num
  have hdef : log1pfP0NfM m W x = add64M m
      (add64M m (mul64M m (lpKd m ur) (f64w W.wL2H)) (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat)) s := by
    unfold log1pfP0NfM; dsimp only [lpUz]
    change add64M m (add64M m (mul64M m (lpKd m ur) (f64w W.wL2H)) (cpTab W.LH ur)) s = _
    rw [eLH]
  rw [hdef]
  exact p0_combine m hF hx ht h1 he1 he2 hj hvz hρ hsep hlogz hexz fA eA fs es bs

/-! ## The shell -/

private theorem ifT {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ifF {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-- The unified fast-path flag holds iff `0x33000000 ≤ ax < 0x7f800000 ∧ ux < 0xbf800000`. -/
theorem fastFlag_iff (x : Binary32) :
    ((if ((wordOf x &&& 0x7fffffff#32) - 0x33000000#32).toNat < (0x4c800000#32).toNat then 1#32 else 0#32) &&&
     (if (wordOf x).toNat < (0xbf800000#32).toNat then 1#32 else 0#32)) = 1#32 ↔
    (0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
      ExecFloat.Binary.toNatBits x < 0xbf800000) := by
  have hax : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  have hux : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x
  have hax_lt : (wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
    rw [hax]; exact Nat.mod_lt _ (by norm_num)
  have hsub : ((wordOf x &&& 0x7fffffff#32) - 0x33000000#32).toNat < (0x4c800000#32).toNat ↔
      0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
    rw [BitVec.toNat_sub, hax, show (0x33000000#32).toNat = 0x33000000 from rfl,
      show (0x4c800000#32).toNat = 0x4c800000 from rfl]
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    omega
  have hux_lt : (wordOf x).toNat < (0xbf800000#32).toNat ↔ ExecFloat.Binary.toNatBits x < 0xbf800000 := by
    rw [hux, show (0xbf800000#32).toNat = 0xbf800000 from rfl]
  by_cases h1 : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000
  · by_cases h2 : ExecFloat.Binary.toNatBits x < 0xbf800000
    · simp only [ifT (hsub.2 h1), ifT (hux_lt.2 h2), h1, h2, and_self, iff_true]; decide
    · simp only [ifT (hsub.2 h1), ifF (mt hux_lt.1 h2), h1, h2, and_false, iff_false]; decide
  · have hf : ¬ (0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
        ExecFloat.Binary.toNatBits x < 0xbf800000) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
    simp only [ifF (mt hsub.1 h1), hf, iff_false]
    split_ifs <;> decide

private theorem ends (m : Mode) (ker : Binary32 → Binary64) : Log1pEnds32 (log1pfP0M m ker) := by
  refine ⟨?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · unfold log1pfP0M; simp +decide only [ite_true, ite_false]
  · unfold log1pfP0M; simp +decide only [ite_true, ite_false]
  · obtain ⟨ha, hc⟩ := off_dom h hi
    unfold log1pfP0M; dsimp only
    rw [ifF (by rw [fastFlag_iff]; rcases hc with ⟨_, k2, _⟩ | k <;> omega),
      ifF (by rw [F32.ax_toNat]; show ¬ _ < 0x33000000; omega),
      ifF (by rw [wordOf_eq_iff x 0x7f800000 (by norm_num)]; rcases hc with ⟨_, _, k3⟩ | k <;> omega),
      ifF (by rw [wordOf_eq_iff x 0xbf800000 (by norm_num)]; rcases hc with ⟨k1, _, _⟩ | k <;> omega)]
    exact nan32_isNaN
  · have hz := zero_ax hx h0
    unfold log1pfP0M; dsimp only
    rw [ifF (by rw [fastFlag_iff]; omega),
      ifT (by rw [F32.ax_toNat]; show _ < 0x33000000; omega)]

/-- **`log1pf_p0` in any mode**, faithful, around a signed kernel within `2^-28` from `2^-25` up. -/
theorem log1pfP0M_faithful (m : Mode) {ker : Binary32 → Binary64}
    (hk : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 25 ≤ |F32.val x| → -1 < F32.val x →
      Fin64 (ker x) ∧ |val (ker x) - Real.log (1 + F32.val x)| ≤ |Real.log (1 + F32.val x)| / 2 ^ 28 ∧
        |Real.log (1 + F32.val x)| ≤ 2 ^ 7) :
    Log1pSpec32 (log1pfP0M m ker) 0 := by
  refine ⟨fun x hx h1 => ?_, ends m ker⟩
  have w25 : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  unfold log1pfP0M; dsimp only
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
  · rw [ifF (by rw [fastFlag_iff]; omega),
      ifT (by rw [F32.ax_toNat]; show _ < 0x33000000; exact ht)]
    have ht' := (ax_lt_iff hx (by norm_num)).1 ht
    rw [w25] at ht'
    exact ⟨hx, tiny_faithful ht'⟩
  · have hf_ax : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
      have := F32.fin_ax hx; rwa [F32.ax_toNat] at this
    have hf_ux := dom_lt hx h1
    rw [ifT (by rw [fastFlag_iff]; exact ⟨by omega, hf_ax, hf_ux⟩)]
    have ht' := not_lt.1 (mt (ax_lt_iff hx (by norm_num)).2 ht)
    rw [w25] at ht'
    obtain ⟨fK, eK, hF⟩ := hk x hx ht' h1
    rw [zpow_zero, one_mul]
    exact rndB_near m fK eK hF

/-- **`mathri_log1pf_p0` (FMA) in every mode.** -/
theorem log1pfP0FnFma_faithful {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (name : String) (m : Mode) :
    Log1pSpec32 ((log1pfP0FnFma W name).runM m) 0 := by
  rw [show (log1pfP0FnFma W name).runM m = log1pfP0M m (log1pfP0FmaM m W) from
    funext (log1pfP0FnFma_runM m W name)]
  exact log1pfP0M_faithful m (fun x hx ht h1 => log1pfP0Fma_ok m hF hx ht h1)

/-- **The FMA-free `mathri_log1pf_p0` in every mode.** -/
theorem log1pfP0FnNf_faithful {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (name : String) (m : Mode) :
    Log1pSpec32 ((log1pfP0FnNf W name).runM m) 0 := by
  rw [show (log1pfP0FnNf W name).runM m = log1pfP0M m (log1pfP0NfM m W) from
    funext (log1pfP0FnNf_runM m W name)]
  exact log1pfP0M_faithful m (fun x hx ht h1 => log1pfP0Nf_ok m hF hx ht h1)

/-- A program run in round-to-nearest is the program. -/
theorem fn1_rn {S : (Binary32 → Binary32) → Prop} {f : Fn1} (h : S (f.runM .nearest)) :
    S f.run := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Log1p
