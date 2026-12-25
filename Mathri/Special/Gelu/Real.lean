/-
`erfcx` under a relative change of its argument, for the rounded `|x|/√2` of the `gelu` kernel:
`t·erfcx t` increases and `erfcx t` decreases for `t > 0`, so `erfcx` changes by at most the relative
change of `t` (`erfcx_rel`). The first is `(1 + 2t²)·erfcx t ≥ 2t/√π` (`erfcx_lower`):
`e^(-t²)·(erfcx t - 2t/(√π·(1 + 2t²)))` has the derivative `-4e^(-t²)/(√π·(1 + 2t²)²) < 0` and tends
to `0`.
-/
module

public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Gelu

open FloatLib.Numerics

private noncomputable def kf (c t : ℝ) : ℝ :=
  Real.exp (-t ^ 2) * (erfcx t - c * (t / (1 + 2 * t ^ 2)))

private theorem den0 (t : ℝ) : 0 < 1 + 2 * t ^ 2 := by positivity

private theorem kf_deriv (t : ℝ) : HasDerivAt (kf (2 / √Real.pi))
    (-(2 / √Real.pi) * Real.exp (-t ^ 2) * (2 / (1 + 2 * t ^ 2) ^ 2)) t := by
  set c := 2 / √Real.pi with hc
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (Real.exp (-t ^ 2) * (-(2 * t))) t := by
    have h := ((hasDerivAt_pow 2 t).neg).exp
    simpa using h
  have h2 : HasDerivAt (fun y : ℝ => 1 + 2 * y ^ 2) (4 * t) t := by
    have h := ((hasDerivAt_pow 2 t).const_mul 2).const_add 1
    convert h using 1
    push_cast; ring
  have h3 := ((hasDerivAt_id t).div h2 (den0 t).ne').const_mul c
  have h4 := h1.mul ((hasDerivAt_erfcx t).sub h3)
  refine h4.congr_deriv ?_
  have hd := (den0 t).ne'
  simp only [id, ← hc, Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

private theorem kf_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kf (2 / √Real.pi) t := by
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hc2 : 2 / √Real.pi ≤ 2 := by
    rw [div_le_iff₀ hpi]
    have : (1 : ℝ) ≤ √Real.pi := by
      rw [Real.le_sqrt' one_pos]; linarith only [Real.pi_gt_three]
    linarith only [this]
  have hc0 : 0 < 2 / √Real.pi := by positivity
  have hanti : Antitone (kf (2 / √Real.pi)) := by
    refine antitone_of_deriv_nonpos (fun s => (kf_deriv s).differentiableAt) fun s => ?_
    rw [(kf_deriv s).deriv]
    have h1 : 0 < 2 / √Real.pi * Real.exp (-s ^ 2) * (2 / (1 + 2 * s ^ 2) ^ 2) := by
      have := den0 s; positivity
    linarith only [h1]
  by_contra hn
  push Not at hn
  set k := kf (2 / √Real.pi) t with hk
  set T := t + 2 / (-k) + 1 with hT
  have hkp : 0 < -k := by linarith only [hn]
  have hq : 0 < 2 / (-k) := by positivity
  have hT0 : 0 < T := by linarith only [hT, hq, ht]
  have h1 : kf (2 / √Real.pi) T ≤ k := hanti (by linarith only [hT, hq])
  -- `k(T) ≥ -2e^(-T²)`
  have h2 : -(2 * Real.exp (-T ^ 2)) ≤ kf (2 / √Real.pi) T := by
    unfold kf
    have e0 := Real.exp_pos (-T ^ 2)
    have h3 : T / (1 + 2 * T ^ 2) ≤ 1 := by
      rw [div_le_one (den0 T)]; nlinarith only [sq_nonneg (T - 1), sq_nonneg T]
    have h4 : 2 / √Real.pi * (T / (1 + 2 * T ^ 2)) ≤ 2 * 1 :=
      mul_le_mul hc2 h3 (div_nonneg hT0.le (den0 T).le) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left
      (show -2 ≤ erfcx T - 2 / √Real.pi * (T / (1 + 2 * T ^ 2)) by
        linarith only [h4, erfcx_pos T]) e0.le
    linarith only [h5]
  have h6 : Real.exp (-T ^ 2) ≤ 1 / T := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le hT0 ?_
    have := Real.add_one_le_exp (T ^ 2)
    nlinarith only [this, sq_nonneg (T - 1)]
  have h7 : 2 * (1 / T) < -k := by
    rw [mul_one_div, div_lt_iff₀ hT0]
    have : 2 / (-k) < T := by linarith only [hT, ht]
    rw [div_lt_iff₀ hkp] at this
    linarith only [this]
  linarith only [h1, h2, h6, h7]

/-- **The lower bound**: `2t/√π ≤ (1 + 2t²)·erfcx t` for `t ≥ 0`. -/
theorem erfcx_lower {t : ℝ} (ht : 0 ≤ t) : 2 / √Real.pi * t ≤ (1 + 2 * t ^ 2) * erfcx t := by
  have h := kf_nonneg ht
  unfold kf at h
  have h1 := nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  have h2 := mul_nonneg h1 (den0 t).le
  have e : 2 / √Real.pi * (t / (1 + 2 * t ^ 2)) * (1 + 2 * t ^ 2) = 2 / √Real.pi * t := by
    have := (den0 t).ne'; field_simp
  rw [sub_mul, e] at h2
  linarith only [h2]

/-- `erfcx` decreases on `t ≥ 0`. -/
theorem erfcx_anti : AntitoneOn erfcx (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun s _ => (hasDerivAt_erfcx s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_erfcx s).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [interior_Ici] at hs
  rw [(hasDerivAt_erfcx s).deriv]
  have := mul_erfcx_le (le_of_lt hs)
  have e : 2 / √Real.pi = 2 * (1 / √Real.pi) := by ring
  rw [e]; linarith only [this]

/-- `erfcx` is Lipschitz on `t ≥ 0`: `0 ≤ -erfcx' ≤ 2/√π ≤ 2`. -/
theorem erfcx_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |erfcx s - erfcx t| ≤ 2 * |s - t| := by
  have hc : 2 / √Real.pi ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
    have : (1 : ℝ) ≤ √Real.pi := by
      rw [Real.le_sqrt' one_pos]; linarith only [Real.pi_gt_three]
    linarith only [this]
  have hd : ∀ s : ℝ, HasDerivAt (fun t => erfcx t + 2 * t)
      (2 * s * erfcx s - 2 / √Real.pi + 2 * 1) s :=
    fun s => (hasDerivAt_erfcx s).add ((hasDerivAt_id s).const_mul 2)
  have hm : MonotoneOn (fun t => erfcx t + 2 * t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have := mul_nonneg (le_of_lt hs) (erfcx_pos s).le
    linarith only [this, hc]
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |erfcx a - erfcx b| ≤ 2 * (b - a) := by
    intro a b ha hab
    have h1 := erfcx_anti (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
    have h2 : erfcx a + 2 * a ≤ erfcx b + 2 * b :=
      hm (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab)) hab
    rw [abs_of_nonneg (by linarith only [h1])]
    linarith only [h2]
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (by linarith only [h] : s - t ≤ 0)]
    have := key hs h; linarith only [this]
  · rw [abs_of_nonneg (by linarith only [h] : 0 ≤ s - t), abs_sub_comm]
    exact key ht h

/-- `t·erfcx t` increases on `t ≥ 0`. -/
theorem mul_erfcx_mono : MonotoneOn (fun t => t * erfcx t) (Set.Ici 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t => t * erfcx t)
      (1 * erfcx s + s * (2 * s * erfcx s - 2 / √Real.pi)) s :=
    fun s => (hasDerivAt_id s).mul (hasDerivAt_erfcx s)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [interior_Ici] at hs
  rw [(hd s).deriv]
  have := erfcx_lower (le_of_lt hs)
  linarith only [this]

/-- **A relative change `e` of the argument** changes `erfcx` by at most `e` relative (`t` the exact
argument, `s` the rounded one), for `e ≤ 1`. -/
theorem erfcx_rel {t s e : ℝ} (ht : 0 < t) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (h : |s - t| ≤ e * t) :
    |erfcx s - erfcx t| ≤ e * (1 + 2 * e) * erfcx t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have het : e * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right he1 ht.le
  have hs : 0 < s := by linarith only [h1, het, ht]
  have hE := erfcx_pos t
  have hEs := erfcx_pos s
  have hee : 0 ≤ e * e * erfcx t := by positivity
  rcases le_total t s with hts | hts
  · -- `erfcx s ≤ erfcx t`, `t·erfcx t ≤ s·erfcx s`
    have a := erfcx_anti (Set.mem_Ici.2 ht.le) (Set.mem_Ici.2 hs.le) hts
    have b : t * erfcx t ≤ s * erfcx s :=
      mul_erfcx_mono (Set.mem_Ici.2 ht.le) (Set.mem_Ici.2 hs.le) hts
    rw [abs_of_nonpos (by linarith only [a])]
    have c : s * erfcx s ≤ (t + e * t) * erfcx s :=
      mul_le_mul_of_nonneg_right (by linarith only [h2]) hEs.le
    have d : e * erfcx s ≤ e * erfcx t := mul_le_mul_of_nonneg_left a he0
    have f : erfcx t ≤ (1 + e) * erfcx s := by
      refine le_of_mul_le_mul_left ?_ ht
      linarith only [b, c]
    linarith only [f, d, hee]
  · have a := erfcx_anti (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 ht.le) hts
    have b : s * erfcx s ≤ t * erfcx t :=
      mul_erfcx_mono (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 ht.le) hts
    rw [abs_of_nonneg (by linarith only [a])]
    have c : (t - e * t) * erfcx s ≤ s * erfcx s :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) hEs.le
    have f : (1 - e) * erfcx s ≤ erfcx t := by
      refine le_of_mul_le_mul_left ?_ ht
      linarith only [b, c]
    -- `1/(1 - e) ≤ 1 + e + 2e²`
    have g : erfcx s ≤ 2 * erfcx t := by
      have : 1 / 2 * erfcx s ≤ (1 - e) * erfcx s :=
        mul_le_mul_of_nonneg_right (by linarith only [he1]) hEs.le
      linarith only [this, f]
    have g2 : e * erfcx s ≤ e * erfcx t + e * (e * erfcx s) := by
      have := mul_le_mul_of_nonneg_left f he0
      linarith only [this]
    have g3 : e * (e * erfcx s) ≤ e * (e * (2 * erfcx t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g he0) he0
    linarith only [f, g2, g3]

end Mathri.Special.Gelu
