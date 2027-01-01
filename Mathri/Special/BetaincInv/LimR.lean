/-
The root of `I_y(B, A) = q` for a large `A` depends on `A y` only, nearly. In `w = -log(1 - y)` the ratio of the densities for `A₁ ≤ A₂` is monotone when both
are taken in `A w` (one way) or in `(A + (B-1)/2) w` (the other way), which orders the functions (`mlr`), so the roots (`root_w`).
-/
module

public import Mathri.Special.BetaincInv.Near
import Mathri.Special.BetaincReg.Loss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics Set Filter Topology
open ProbabilityTheory (beta beta_pos)

variable {A B L p q s t : ℝ}

/-- **Two functions from 0 to 1 whose derivatives have a monotone ratio are ordered.** -/
theorem mlr {H K h k : ℝ → ℝ} (dH : ∀ s, 0 < s → HasDerivAt H (h s) s) (dK : ∀ s, 0 < s → HasDerivAt K (k s) s) (k0 : ∀ s, 0 < s → 0 < k s)
    (mo : ∀ s t, 0 < s → s ≤ t → h s * k t ≤ h t * k s) (H0 : Tendsto H (𝓝[>] 0) (𝓝 0)) (K0 : Tendsto K (𝓝[>] 0) (𝓝 0))
    (H1 : Tendsto H atTop (𝓝 1)) (K1 : Tendsto K atTop (𝓝 1)) (Kp : ∀ s, 0 < s → 0 ≤ K s) (Kl : ∀ s, 0 < s → K s ≤ 1) (hs : 0 < s) : H s ≤ K s := by
  obtain ⟨r, hr⟩ : ∃ r, r = h s / k s := ⟨_, rfl⟩
  have ks := k0 s hs
  have hrk : h s = r * k s := by rw [hr]; field_simp
  have d : ∀ t, 0 < t → HasDerivAt (fun t => H t - r * K t) (h t - r * k t) t := fun t ht => (dH t ht).sub ((dK t ht).const_mul r)
  have lo : H s - r * K s ≤ 0 := by
    have m : AntitoneOn (fun t => H t - r * K t) (Ioc 0 s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 s) (fun t ht => (d t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (d t (interior_subset ht).1).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht := interior_subset ht
      rw [(d t ht.1).deriv]
      have := mo t s ht.1 ht.2
      rw [hrk] at this
      have := le_of_mul_le_mul_right (by linarith only [this] : h t * k s ≤ r * k t * k s) ks
      linarith only [this]
    have T : Tendsto (fun t => H t - r * K t) (𝓝[>] 0) (𝓝 (0 - r * 0)) := H0.sub (K0.const_mul r)
    rw [mul_zero, sub_zero] at T
    refine ge_of_tendsto T ?_
    filter_upwards [Ioc_mem_nhdsGT hs] with t ht
    exact m ht ⟨hs, le_rfl⟩ ht.2
  have hi : H s - r * K s ≤ 1 - r := by
    have m : MonotoneOn (fun t => H t - r * K t) (Ici s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici s) (fun t ht => (d t (hs.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => (d t (hs.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht : s ≤ t := interior_subset ht
      rw [(d t (hs.trans_le ht)).deriv]
      have := mo s t hs ht
      rw [hrk] at this
      have := le_of_mul_le_mul_right (by linarith only [this] : r * k t * k s ≤ h t * k s) ks
      linarith only [this]
    have T : Tendsto (fun t => H t - r * K t) atTop (𝓝 (1 - r * 1)) := H1.sub (K1.const_mul r)
    rw [mul_one] at T
    refine ge_of_tendsto T ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    exact m self_mem_Ici ht ht
  by_contra c
  have c := not_le.1 c
  have r1 : 1 < r := by
    by_contra c'
    have := mul_le_mul_of_nonneg_right (not_lt.1 c') (Kp s hs)
    linarith only [this, lo, c]
  have := mul_nonneg (by linarith only [r1] : 0 ≤ r - 1) (by linarith only [Kl s hs] : 0 ≤ 1 - K s)
  linarith only [this, hi, c]

/-! ## The densities in `s = L w` -/

/-- The point. -/
noncomputable def yw (L s : ℝ) : ℝ := 1 - Real.exp (-(s / L))

theorem yw_pos (hL : 0 < L) (hs : 0 < s) : 0 < yw L s ∧ yw L s < 1 := by
  have h := div_pos hs hL
  have e : Real.exp (-(s / L)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith only [h])
  exact ⟨by unfold yw; linarith only [e], by unfold yw; linarith only [Real.exp_pos (-(s / L))]⟩

/-- The exponent of the density. -/
private noncomputable def el (A B L s : ℝ) : ℝ := (B - 1) * Real.log (yw L s) - A / L * s

private noncomputable def dw (A B L s : ℝ) : ℝ := 1 / (L * beta B A) * Real.exp (el A B L s)

private theorem yw_der : HasDerivAt (yw L) (Real.exp (-(s / L)) / L) s := by
  have n : HasDerivAt (fun s => -(s / L)) (-(1 / L)) s := ((hasDerivAt_id s).div_const L).neg
  refine (n.exp.const_sub 1).congr_deriv ?_
  ring

private theorem inc_dw (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) (hs : 0 < s) : HasDerivAt (fun s => betainc B A (yw L s)) (dw A B L s) s := by
  obtain ⟨y0, y1⟩ := yw_pos hL hs
  refine ((inc_der (b := A) hB y0 y1).comp s yw_der).congr_deriv ?_
  have e1 : 1 - yw L s = Real.exp (-(s / L)) := by unfold yw; ring
  have E := Real.exp_pos (-(s / L))
  have b := beta_pos hB hA
  have pB : yw L s ^ B = yw L s * Real.exp ((B - 1) * Real.log (yw L s)) := by
    nth_rw 2 [← Real.exp_log y0]
    rw [Real.rpow_def_of_pos y0, ← Real.exp_add]; congr 1; ring
  have pA : Real.exp (-(s / L)) ^ A = Real.exp (-(A / L * s)) := by rw [← Real.exp_mul]; congr 1; ring
  unfold dn dw el
  rw [e1, pB, pA, Real.exp_sub, Real.exp_neg (A / L * s)]
  field_simp

private theorem lim0 (hB : 0 < B) (hL : 0 < L) : Tendsto (fun s => betainc B A (yw L s)) (𝓝[>] 0) (𝓝 0) := by
  have c := inc_cont (b := A) hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0 ⟨le_rfl, by norm_num⟩
  have c : Tendsto (fun x => betainc B A x) (𝓝[Icc 0 (1 / 2)] 0) (𝓝 0) := by
    have z : betainc B A 0 = 0 := by simp [betainc]
    simpa only [ContinuousWithinAt, z] using c
  refine c.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : ContinuousAt (yw L) 0 := yw_der.continuousAt
    have h : yw L 0 = 0 := by simp [yw]
    have := this.tendsto
    rw [h] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have : ContinuousAt (yw L) 0 := yw_der.continuousAt
    have h : yw L 0 < 1 / 2 := by simp [yw]
    filter_upwards [nhdsWithin_le_nhds (this.eventually_lt continuousAt_const h), self_mem_nhdsWithin] with s h1 h2
    exact ⟨(yw_pos hL h2).1.le, h1.le⟩

private theorem lim1 (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) : Tendsto (fun s => betainc B A (yw L s)) atTop (𝓝 1) := by
  have E : Tendsto (fun s : ℝ => Real.exp (-(s / L))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hL)
  have c := inc_cont (b := B) hA (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0 ⟨le_rfl, by norm_num⟩
  have c : Tendsto (fun x => betainc A B x) (𝓝[Icc 0 (1 / 2)] 0) (𝓝 0) := by
    have z : betainc A B 0 = 0 := by simp [betainc]
    simpa only [ContinuousWithinAt, z] using c
  have T : Tendsto (fun s => betainc A B (Real.exp (-(s / L)))) atTop (𝓝 0) := by
    refine c.comp (tendsto_nhdsWithin_iff.2 ⟨E, ?_⟩)
    filter_upwards [E.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with s h
    exact ⟨(Real.exp_pos _).le, h.le⟩
  have T' := T.const_sub 1
  rw [sub_zero] at T'
  refine T'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  obtain ⟨y0, y1⟩ := yw_pos hL hs
  have := betainc_add_betainc hB hA y0.le y1.le
  rw [show 1 - yw L s = Real.exp (-(s / L)) by unfold yw; ring] at this
  linarith only [this]

/-- The order of the functions from that of the exponents. -/
private theorem inc_le {A₁ A₂ L₁ L₂ : ℝ} (a1 : 0 < A₁) (a2 : 0 < A₂) (hB : 0 < B) (l1 : 0 < L₁) (l2 : 0 < L₂)
    (m : ∀ s t, 0 < s → s ≤ t → el A₁ B L₁ s - el A₂ B L₂ s ≤ el A₁ B L₁ t - el A₂ B L₂ t) (hs : 0 < s) :
    betainc B A₁ (yw L₁ s) ≤ betainc B A₂ (yw L₂ s) := by
  have b1 := beta_pos hB a1
  have b2 := beta_pos hB a2
  refine mlr (fun s hs => inc_dw a1 hB l1 hs) (fun s hs => inc_dw a2 hB l2 hs) (fun s _ => by unfold dw; positivity) (fun s t h0 h => ?_)
    (lim0 hB l1) (lim0 hB l2) (lim1 a1 hB l1) (lim1 a2 hB l2) (fun s hs => (betainc_pos hB a2 (yw_pos l2 hs).1 (yw_pos l2 hs).2.le).le)
    (fun s hs => betainc_le_one hB a2 (yw_pos l2 hs).1.le (yw_pos l2 hs).2.le) hs
  unfold dw
  have e : Real.exp (el A₁ B L₁ s) * Real.exp (el A₂ B L₂ t) ≤ Real.exp (el A₁ B L₁ t) * Real.exp (el A₂ B L₂ s) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith only [m s t h0 h]
  have := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1 / (L₁ * beta B A₁) * (1 / (L₂ * beta B A₂)))
  linarith only [this]

/-! ## The two ratios -/

private noncomputable def uw (p q s : ℝ) : ℝ := Real.log (1 - Real.exp (-(q * s))) - Real.log (1 - Real.exp (-(p * s)))

private theorem ld (hp : 0 < p) (hs : 0 < s) : HasDerivAt (fun s => Real.log (1 - Real.exp (-(p * s)))) (p / (Real.exp (p * s) - 1)) s := by
  have h := mul_pos hp hs
  have e : Real.exp (-(p * s)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith only [h])
  have e' : 1 < Real.exp (p * s) := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h
  have n : HasDerivAt (fun s => -(p * s)) (-(p * 1)) s := ((hasDerivAt_id s).const_mul p).neg
  refine ((n.exp.const_sub 1).log (by linarith only [e])).congr_deriv ?_
  rw [Real.exp_neg] at e ⊢
  have E := Real.exp_pos (p * s)
  have n1 : Real.exp (p * s) - 1 ≠ 0 := by linarith only [e']
  have n2 : 1 - (Real.exp (p * s))⁻¹ ≠ 0 := by linarith only [e]
  field_simp

private theorem uw_anti (hp : 0 < p) (pq : p ≤ q) (h0 : 0 < s) (h : s ≤ t) : uw p q t ≤ uw p q s := by
  have hq := hp.trans_le pq
  have d : ∀ t, 0 < t → HasDerivAt (uw p q) (q / (Real.exp (q * t) - 1) - p / (Real.exp (p * t) - 1)) t := fun t ht => (ld hq ht).sub (ld hp ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_) h0 (h0.trans_le h) h
  have ht : 0 < t := interior_subset ht
  rw [(d t ht).deriv, sub_nonpos]
  have e1 : 1 < Real.exp (p * t) := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (mul_pos hp ht)
  have e2 : 1 < Real.exp (q * t) := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (mul_pos hq ht)
  rw [div_le_div_iff₀ (by linarith only [e2]) (by linarith only [e1])]
  have c := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (q * t)) (by rw [sub_nonneg, div_le_one hq]; exact pq : 0 ≤ 1 - p / q) (by positivity : 0 ≤ p / q) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at c
  rw [show p / q * (q * t) = p * t by field_simp] at c
  have := mul_le_mul_of_nonneg_left c hq.le
  rw [show q * (1 - p / q + p / q * Real.exp (q * t)) = q - p + p * Real.exp (q * t) by field_simp] at this
  linarith only [this]

/-- `u/(e^u - 1) + u/2` increases. -/
private theorem coth_mono {u v : ℝ} (h0 : 0 < u) (h : u ≤ v) : u / (Real.exp u - 1) + u / 2 ≤ v / (Real.exp v - 1) + v / 2 := by
  have g : ∀ u : ℝ, 0 < u → 0 < Real.exp u - 1 := fun u hu => by
    have : 1 < Real.exp u := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hu
    linarith only [this]
  have d : ∀ u : ℝ, 0 < u → HasDerivAt (fun u : ℝ => u / (Real.exp u - 1) + u / 2)
      ((1 * (Real.exp u - 1) - u * Real.exp u) / (Real.exp u - 1) ^ 2 + 1 / 2) u := fun u hu =>
    ((hasDerivAt_id u).div ((Real.hasDerivAt_exp u).sub_const 1) (g u hu).ne').add ((hasDerivAt_id u).div_const 2)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_) h0 (h0.trans_le h) h
  have ht : 0 < t := interior_subset ht
  rw [(d t ht).deriv]
  have G := g t ht
  have E := Real.exp_pos t
  have S : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht.le
  rw [Real.sinh_eq, Real.exp_neg] at S
  have S2 := mul_le_mul_of_nonneg_right S E.le
  rw [show (Real.exp t - (Real.exp t)⁻¹) / 2 * Real.exp t = (Real.exp t ^ 2 - 1) / 2 by field_simp] at S2
  rw [div_add_div _ _ (by positivity) (by norm_num)]
  refine div_nonneg ?_ (by positivity)
  linarith only [S2]

private theorem vw_mono (hp : 0 < p) (pq : p ≤ q) (h0 : 0 < s) (h : s ≤ t) : uw p q s + (q - p) / 2 * s ≤ uw p q t + (q - p) / 2 * t := by
  have hq := hp.trans_le pq
  have d : ∀ t, 0 < t → HasDerivAt (fun t => uw p q t + (q - p) / 2 * t) (q / (Real.exp (q * t) - 1) - p / (Real.exp (p * t) - 1) + (q - p) / 2) t := fun t ht =>
    (((ld hq ht).sub (ld hp ht)).add ((hasDerivAt_id t).const_mul ((q - p) / 2))).congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_) h0 (h0.trans_le h) h
  have ht : 0 < t := interior_subset ht
  rw [(d t ht).deriv]
  have := coth_mono (mul_pos hp ht) (mul_le_mul_of_nonneg_right pq ht.le)
  have e : ∀ z : ℝ, z * t / (Real.exp (z * t) - 1) = z / (Real.exp (z * t) - 1) * t := fun z => by ring
  rw [e, e] at this
  by_contra c
  have := mul_neg_of_neg_of_pos (not_le.1 c) ht
  linarith only [this, ‹p / (Real.exp (p * t) - 1) * t + p * t / 2 ≤ _›]

/-! ## The roots -/

private theorem yw_uw (L s : ℝ) : yw L s = 1 - Real.exp (-(1 / L * s)) := by unfold yw; congr 3; ring

/-- The order of the roots. -/
private theorem root_le {A₁ A₂ L₁ L₂ w₁ w₂ Q : ℝ} (a1 : 0 < A₁) (a2 : 0 < A₂) (hB : 0 < B) (l1 : 0 < L₁) (l2 : 0 < L₂) (h1 : 0 < w₁) (h2 : 0 < w₂)
    (e1 : betainc B A₁ (1 - Real.exp (-w₁)) = Q) (e2 : betainc B A₂ (1 - Real.exp (-w₂)) = Q)
    (m : ∀ s t, 0 < s → s ≤ t → el A₁ B L₁ s - el A₂ B L₂ s ≤ el A₁ B L₁ t - el A₂ B L₂ t) : L₂ * w₂ ≤ L₁ * w₁ := by
  have s1 := mul_pos l1 h1
  have H := inc_le a1 a2 hB l1 l2 m s1
  have y1 : yw L₁ (L₁ * w₁) = 1 - Real.exp (-w₁) := by unfold yw; congr 3; field_simp
  have y2 : yw L₂ (L₂ * w₂) = 1 - Real.exp (-w₂) := by unfold yw; congr 3; field_simp
  rw [y1, e1, ← e2, ← y2] at H
  by_contra c
  have c := not_le.1 c
  refine absurd H (not_le.2 (inc_strict hB a2 (yw_pos l2 s1).1 (yw_pos l2 (mul_pos l2 h2)).2 ?_))
  unfold yw
  have := Real.exp_lt_exp.2 (neg_lt_neg (div_lt_div_of_pos_right c l2))
  linarith only [this]

/-- **The root depends on `A w` only.** -/
theorem root_w {A₁ A₂ w₁ w₂ Q : ℝ} (a1 : 1 ≤ A₁) (h : A₁ ≤ A₂) (hB : 0 < B) (h1 : 0 < w₁) (h2 : 0 < w₂)
    (e1 : betainc B A₁ (1 - Real.exp (-w₁)) = Q) (e2 : betainc B A₂ (1 - Real.exp (-w₂)) = Q) : |A₂ * w₂ - A₁ * w₁| ≤ |B - 1| / 2 * w₁ := by
  have a0 : 0 < A₁ := by linarith only [a1]
  have b0 : 0 < A₂ := by linarith only [a1, h]
  obtain ⟨c, hc⟩ : ∃ c, c = (B - 1) / 2 := ⟨_, rfl⟩
  have c0 : -(1 / 2) < c := by rw [hc]; linarith only [hB]
  have l1 : 0 < A₁ + c := by linarith only [c0, a1]
  have l2 : 0 < A₂ + c := by linarith only [l1, h]
  have i1 : 1 / A₂ ≤ 1 / A₁ := one_div_le_one_div_of_le a0 h
  have i2 : 1 / (A₂ + c) ≤ 1 / (A₁ + c) := one_div_le_one_div_of_le l1 (by linarith only [h])
  have eB : B - 1 = 2 * c := by rw [hc]; ring
  have E1 : ∀ s, el A₁ B A₁ s - el A₂ B A₂ s = 2 * c * uw (1 / A₂) (1 / A₁) s := fun s => by
    unfold el uw; rw [yw_uw, yw_uw, div_self a0.ne', div_self b0.ne', eB]; ring
  have E2 : ∀ s, el A₁ B (A₁ + c) s - el A₂ B (A₂ + c) s = 2 * c * (uw (1 / (A₂ + c)) (1 / (A₁ + c)) s + (1 / (A₁ + c) - 1 / (A₂ + c)) / 2 * s) := fun s => by
    unfold el uw; rw [yw_uw, yw_uw, eB]
    have q1 : A₁ / (A₁ + c) = 1 - c * (1 / (A₁ + c)) := by field_simp; ring
    have q2 : A₂ / (A₂ + c) = 1 - c * (1 / (A₂ + c)) := by field_simp; ring
    rw [q1, q2]; ring
  have p1 : 0 < 1 / A₂ := by positivity
  have p2 : 0 < 1 / (A₂ + c) := by positivity
  rw [eB, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero]
  rcases le_total 0 c with k | k
  · have r1 := root_le a0 b0 hB l1 l2 h1 h2 e1 e2 fun s t h0 hst => by
      rw [E2, E2]; exact mul_le_mul_of_nonneg_left (vw_mono p2 i2 h0 hst) (by linarith only [k])
    have r2 := root_le b0 a0 hB b0 a0 h2 h1 e2 e1 fun s t h0 hst => by
      have := mul_le_mul_of_nonneg_left (uw_anti p1 i1 h0 hst) (by linarith only [k] : 0 ≤ 2 * c)
      rw [← E1, ← E1] at this; linarith only [this]
    have := mul_nonneg k h2.le
    rw [abs_of_nonneg k, abs_of_nonneg (by linarith only [r2])]
    linarith only [r1, this]
  · have r1 := root_le b0 a0 hB l2 l1 h2 h1 e2 e1 fun s t h0 hst => by
      have := mul_le_mul_of_nonpos_left (vw_mono p2 i2 h0 hst) (by linarith only [k] : 2 * c ≤ 0)
      rw [← E2, ← E2] at this; linarith only [this]
    have r2 := root_le a0 b0 hB a0 b0 h1 h2 e1 e2 fun s t h0 hst => by
      rw [E1, E1]; exact mul_le_mul_of_nonpos_left (uw_anti p1 i1 h0 hst) (by linarith only [k])
    have := mul_nonneg (neg_nonneg.2 k) h2.le
    rw [abs_of_nonpos k, abs_of_nonpos (by linarith only [r2])]
    linarith only [r1, this]

end Mathri.Special.BetaincInv
