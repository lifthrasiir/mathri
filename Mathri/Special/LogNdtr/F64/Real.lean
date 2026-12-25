/-
The real facts of the binary64 `log_ndtr`: how `erfcx`, `log` and `log(1 - ·)` move with a relative
error of their arguments.
-/
module

public import Mathri.Special.LogNdtr.F32.P0.Near
public import Mathri.Special.Erfcx.F64.Rel
import Mathri.Special.Erfcx.F64.Asym
import Mathri.F64.Word
import Mathri.F64.EFT
public import Mathri.Special.LogNdtr.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.F64 FloatLib.Floats FloatLib.Numerics Set

set_option exponentiation.threshold 2000

/-- An ulp, from above. -/
theorem ulp_le (v : ℝ) : F64.ulp v ≤ 1 / 2 ^ 52 * |v| + 2 * η := by
  have h := halfUlp_le v
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at h
  have e : Formats.BinaryInterchange.Model.halfUlpAt F64.fmt v = F64.ulp v / 2 := by
    unfold Formats.BinaryInterchange.Model.halfUlpAt; ring
  rw [e] at h
  linarith only [h]

/-! ## `erfcx` -/

private theorem pi_lo : 177 / 100 ≤ √Real.pi := by
  rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
  have := Real.pi_gt_d2; norm_num at this ⊢; linarith only [this]

theorem erfcx_antitone : AntitoneOn erfcx (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun y _ => (hasDerivAt_erfcx y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_erfcx y).differentiableAt.differentiableWithinAt) fun y hy => ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_erfcx y).deriv]
  have := mul_erfcx_le (le_of_lt hy)
  have e : 2 / √Real.pi = 2 * (1 / √Real.pi) := by ring
  rw [e]; linarith only [this]

private theorem erf_one_enc : (Enclosure.erf 1 40).hi ≤ 8428 / 10000 := by decide +kernel

theorem erfcx_one_ge : 427 / 1000 ≤ erfcx 1 := by
  have hc := ((Enclosure.converges_erf 1).contains 40).2
  have hb := (Rat.cast_le (K := ℝ)).2 erf_one_enc
  push_cast at hc hb
  have he := Real.exp_one_gt_d9
  unfold erfcx erfc
  rw [one_pow]
  have h1 : 1572 / 10000 ≤ 1 - erf 1 := by linarith only [hc, hb]
  have := mul_le_mul he.le h1 (by norm_num) (Real.exp_pos 1).le
  norm_num at this ⊢; linarith only [this]

private theorem erf_six_enc : (Enclosure.erf (6 / 10) 40).lo ≥ 603 / 1000 := by decide +kernel

theorem erfcx_six : erfcx (6 / 10) ≤ 9 / 10 := by
  have hc := ((Enclosure.converges_erf (6 / 10)).contains 40).1
  have hb := (Rat.cast_le (K := ℝ)).2 erf_six_enc
  push_cast at hc hb
  have he : Real.exp ((6 / 10 : ℝ) ^ 2) ≤ 5 / 3 := by
    have h2 := Real.add_one_le_exp (-(36 / 100 : ℝ))
    have h3 : Real.exp (36 / 100) * Real.exp (-(36 / 100 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hp := Real.exp_pos (36 / 100 : ℝ)
    rw [show (6 / 10 : ℝ) ^ 2 = 36 / 100 by norm_num]
    nlinarith only [h2, h3, hp]
  unfold erfcx erfc
  have h1 : 1 - erf (6 / 10) ≤ 397 / 1000 := by linarith only [hc, hb]
  have := mul_le_mul he h1 (erfc_pos (6 / 10)).le (by norm_num)
  norm_num at this ⊢; linarith only [this]

/-- **`erfcx` at an approximate argument.** -/
theorem erfcx_arg {t T ε : ℝ} (hT : 0 < T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 40)
    (h : |t - T| ≤ ε * T) : |erfcx t - erfcx T| ≤ 27 / 10 * ε * erfcx T := by
  have hpi := pi_lo
  have hpi0 : 0 < √Real.pi := by linarith only [hpi]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hεT : ε * T ≤ 1 / 2 ^ 40 * T := mul_le_mul_of_nonneg_right hε hT.le
  have ht : T * (999 / 1000) ≤ t := by norm_num at hεT; linarith only [h1, hεT, hT]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  rcases le_total T 1 with h3 | h3
  · have hs := abs_erfcx_sub_erfcx_le t T
    have e : max 0 (-min t T) = 0 :=
      max_eq_left (by linarith only [le_min ht0.le hT.le])
    have e2 : erfcxSlope 0 = 2 / √Real.pi := by unfold erfcxSlope; simp
    rw [e, e2] at hs
    have h4 : 2 / √Real.pi ≤ 113 / 100 := by
      rw [div_le_iff₀ hpi0]; linarith only [hpi]
    have h5 := erfcx_one_ge.trans (erfcx_antitone (mem_Ici.2 hT.le) (mem_Ici.2 zero_le_one) h3)
    have h6 := mul_le_mul h4 (h.trans (mul_le_mul_of_nonneg_left h3 hε0)) (abs_nonneg _)
      (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 27 / 10 * ε)
    linarith only [hs, h6, h7, hε0]
  · -- the slope at `y ≥ 0.999·T` is at most `1/(√π·y²)`
    have hsl : ∀ y ∈ Ici (T * (999 / 1000)), ‖2 * y * erfcx y - 2 / √Real.pi‖ ≤
        1 / √Real.pi / (T * (999 / 1000)) ^ 2 := by
      intro y hy
      have hy1 : T * (999 / 1000) ≤ y := hy
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
      have g1 := mul_erfcx_le hy0.le
      have s1 := sum_erfcxTerm_le hy0 1
      have e1 : ∑ k ∈ Finset.range (2 * 1), erfcxTerm y k = 1 - 1 / 2 / y ^ 2 := by
        simp [Finset.sum_range_succ, erfcxTerm]; ring
      rw [e1] at s1
      have s2 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 1 / √Real.pi)
      have e2 : 1 / √Real.pi * (√Real.pi * y * erfcx y) = y * erfcx y := by field_simp
      rw [e2] at s2
      have g2 : 1 / √Real.pi / y ^ 2 ≤ 1 / √Real.pi / (T * (999 / 1000)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hy1 2)
      have e3 : 1 / √Real.pi * (1 - 1 / 2 / y ^ 2) =
          1 / √Real.pi - 1 / 2 * (1 / √Real.pi / y ^ 2) := by ring
      rw [e3] at s2
      have e4 : 2 / √Real.pi = 2 * (1 / √Real.pi) := by ring
      have g3 : 0 ≤ 1 / √Real.pi / y ^ 2 := by positivity
      rw [Real.norm_eq_abs, e4, abs_le]
      constructor <;> linarith only [g1, g2, g3, s2]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_erfcx y).hasDerivWithinAt) hsl (convex_Ici (T * (999 / 1000)))
      (show T ∈ Ici (T * (999 / 1000)) from mem_Ici.2 (by linarith only [hT]))
      (show t ∈ Ici (T * (999 / 1000)) from ht)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    refine (hm.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
    have h5 := Erfcx.erfcx_ge_inv h3
    have h6 : 1 / 2 / T ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [h3]
    have h7 : 1 / 2 * (1 / √Real.pi / T) ≤ erfcx T :=
      (mul_le_mul_of_nonneg_right (by linarith only [h6]) (by positivity)).trans h5
    have e : 1 / √Real.pi / (T * (999 / 1000)) ^ 2 * (ε * T) =
        (1000 / 999) ^ 2 * ε * (1 / √Real.pi / T) := by field_simp
    rw [e]
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 27 / 10 * ε)
    have h9 : 0 ≤ ε * (1 / √Real.pi / T) := by positivity
    generalize 1 / √Real.pi / T = q at h8 h9 ⊢
    norm_num at h8 ⊢
    linarith only [h8, h9]

/-! ## The logarithms -/

/-- `log` at an approximate argument. -/
theorem log_near {a b c : ℝ} (hb : 0 < b) (hc : c ≤ 1 / 2 ^ 40) (h : |a - b| ≤ c * b) :
    0 < a ∧ |Real.log a - Real.log b| ≤ (1 + 1 / 2 ^ 39) * c := by
  have hc0 : 0 ≤ c := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hb
    linarith only [this, h, abs_nonneg (a - b)]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hcb := mul_le_mul_of_nonneg_right hc hb.le
  have ha : 0 < a := by norm_num at hcb; linarith only [h1, hcb, hb]
  refine ⟨ha, ?_⟩
  have k1 : Real.log a - Real.log b ≤ c := by
    rw [← Real.log_div ha.ne' hb.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb]; linarith only [h2]
  have k2 : Real.log b - Real.log a ≤ (1 + 1 / 2 ^ 39) * c := by
    rw [← Real.log_div hb.ne' ha.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ ha]
    have t1 : b * (1 - c) ≤ a := by linarith only [h1]
    have t2 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ (1 + 1 / 2 ^ 39) * c + 1)
    refine le_trans ?_ t2
    have t3 : 0 ≤ c * (1 / 2 ^ 39 - (1 + 1 / 2 ^ 39) * c) := by
      refine mul_nonneg hc0 ?_
      norm_num at hc ⊢; linarith only [hc]
    have t4 := mul_nonneg hb.le t3
    have e : ((1 + 1 / 2 ^ 39) * c + 1) * (b * (1 - c)) =
        b + b * (c * (1 / 2 ^ 39 - (1 + 1 / 2 ^ 39) * c)) := by ring
    rw [e]; linarith only [t4]
  have k3 : c ≤ (1 + 1 / 2 ^ 39) * c := by
    have : 0 ≤ 1 / 2 ^ 39 * c := by positivity
    linarith only [this]
  rw [abs_le]; constructor <;> linarith only [k1, k2, k3]

/-- `log(1 - ·)` at an approximate argument, relative to its value: `K` bounds the condition number
`w/((1-w)·|log(1-w)|)`. -/
theorem log1m_near {w w' c e K : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hK : 2 - w ≤ 2 * K * (1 - w))
    (hc0 : 0 ≤ c) (he0 : 0 ≤ e) (hc : c ≤ 1 / 2 ^ 46) (he : e ≤ 1 / 2 ^ 46)
    (h : |w' - w| ≤ c * w + e) :
    |Real.log (1 - w') - Real.log (1 - w)| ≤
      (1 + 1 / 2 ^ 39) * (c * K * |Real.log (1 - w)| + 2 * e) := by
  have h1 : 0 < 1 - w := by linarith only [hw2]
  have hK0 : 0 < K := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (show 2 * K ≤ 0 by linarith only [not_lt.1 hn]) h1.le
    linarith only [this, hK, hw2]
  -- the logarithm from below
  have hL : 2 * w ≤ |Real.log (1 - w)| * (2 - w) := by
    have h2 := Real.le_log_one_add_of_nonneg (x := w / (1 - w)) (by positivity)
    have e1 : 1 + w / (1 - w) = (1 - w)⁻¹ := by field_simp; ring
    have e2 : 2 * (w / (1 - w)) / (w / (1 - w) + 2) = 2 * w / (2 - w) := by
      have : 2 - w ≠ 0 := by linarith only [hw2] |> ne_of_gt
      have h3 : w / (1 - w) + 2 = (2 - w) / (1 - w) := by field_simp; ring
      rw [h3]; field_simp
    rw [e1, e2, Real.log_inv, div_le_iff₀ (by linarith only [hw2])] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (neg_le_abs _) (by linarith only [hw2]))
  have hwK : w ≤ K * |Real.log (1 - w)| * (1 - w) := by
    have := mul_le_mul_of_nonneg_left hK (abs_nonneg (Real.log (1 - w)))
    linarith only [this, hL]
  set F := |Real.log (1 - w)|
  have hbound : |(1 - w') - (1 - w)| ≤ (c * K * F + 2 * e) * (1 - w) := by
    rw [show (1 - w') - (1 - w) = -(w' - w) by ring, abs_neg]
    have t1 := mul_le_mul_of_nonneg_left hwK hc0
    have t2 : e ≤ 2 * e * (1 - w) := by nlinarith only [he0, hw2]
    linarith only [h, t1, t2]
  have hbound2 : |(1 - w') - (1 - w)| ≤ (2 * (c * w + e)) * (1 - w) := by
    rw [show (1 - w') - (1 - w) = -(w' - w) by ring, abs_neg]
    have : 0 ≤ c * w + e := by positivity
    nlinarith only [h, this, hw2]
  -- `log_near` wants a small constant: take the smaller of the two
  set d := min (c * K * F + 2 * e) (2 * (c * w + e)) with hd
  have hdb : |(1 - w') - (1 - w)| ≤ d * (1 - w) := by
    rw [hd, min_mul_of_nonneg _ _ h1.le]; exact le_min hbound hbound2
  have hd1 : d ≤ 1 / 2 ^ 40 := by
    refine (min_le_right _ _).trans ?_
    have := mul_le_mul hc hw2 hw.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 46)
    norm_num at this he ⊢; linarith only [this, he]
  refine (log_near h1 hd1 hdb).2.trans ?_
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

end Mathri.Special.LogNdtr
