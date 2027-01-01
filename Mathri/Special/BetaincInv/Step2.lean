/-
The step of the second order, for `I` itself and for `log I` alike: `F' = G`, `G' = G H`. For a residual `G(0) e` the root is next to
`e - H(0) e^2/2` (`step2`).
-/
module

public import Mathri.Special.BetaincInv.Real
public import Mathri.Special.BetaincInv.Step

@[expose] public section

namespace Mathri.Special.BetaincInv

/-- `F' = G`, `G' = G H` on `[-D, D]`, where `H` is within `L |t|` of its value at 0. -/
structure Flow2 (F G H : ℝ → ℝ) (L D : ℝ) : Prop where
  hF : ∀ t, |t| ≤ D → HasDerivAt F (G t) t
  hG : ∀ t, |t| ≤ D → HasDerivAt G (G t * H t) t
  g0 : ∀ t, |t| ≤ D → 0 < G t
  hH : ∀ t, |t| ≤ D → |H t - H 0| ≤ L * |t|

variable {F G H : ℝ → ℝ} {L D K : ℝ}

/-- `H` on the interval. -/
private theorem H_le (W : Flow2 F G H L D) (L0 : 0 ≤ L) (hK : |H 0| ≤ K) {t : ℝ} (ht : |t| ≤ D) : |H t| ≤ K + L * D := by
  have h := W.hH t ht
  have h1 := abs_sub_abs_le_abs_sub (H t) (H 0)
  have h2 := mul_le_mul_of_nonneg_left ht L0
  linarith only [h, h1, h2, hK]

/-- `G` on the interval: within `8/7 M |t|` of `G 0`. -/
private theorem G_near (W : Flow2 F G H L D) (L0 : 0 ≤ L) (hK : |H 0| ≤ K) (h8 : (K + L * D) * D ≤ 1 / 8) (D0 : 0 ≤ D) :
    ∀ t, |t| ≤ D → |G t - G 0| ≤ 8 / 7 * (K + L * D) * G 0 * |t| := by
  have z : |(0 : ℝ)| ≤ D := by simpa using D0
  have M0 : 0 ≤ K + L * D := (abs_nonneg _).trans (H_le W L0 hK z)
  obtain ⟨r, hr, hM⟩ := top D0 W.hG
  have B : ∀ t, |t| ≤ D → |G t * H t| ≤ |G r| * (K + L * D) := fun t ht => by
    rw [abs_mul]; exact mul_le_mul (hM t ht) (H_le W L0 hK ht) (abs_nonneg _) (abs_nonneg _)
  have hd := move W.hG B hr
  have g0 := W.g0 0 z
  have gr := W.g0 r hr
  rw [abs_of_pos gr] at hd B
  have h1 := (abs_le.1 hd).2
  have h2 : G r * (K + L * D) * D ≤ G r * (1 / 8) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h8 gr.le
  have h3 : G r ≤ 8 / 7 * G 0 := by linarith only [h1, h2]
  intro t ht
  have hu : ∀ s, |s| ≤ D → HasDerivAt (fun s => G s - G 0) (G s * H s) s := fun s hs => (W.hG s hs).sub_const _
  have := int_pow (C := 8 / 7 * (K + L * D) * G 0) 0 hu (sub_self _) (fun s hs => by
    rw [pow_zero, mul_one]
    refine (B s hs).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h3 M0]) ht
  simpa using this

/-- Taylor's formula. -/
theorem taylor2 (W : Flow2 F G H L D) (L0 : 0 ≤ L) (hK : |H 0| ≤ K) (h8 : (K + L * D) * D ≤ 1 / 8) (D0 : 0 ≤ D) {t : ℝ} (ht : |t| ≤ D) :
    |F t - F 0 - G 0 * (t + H 0 * t ^ 2 / 2)| ≤ G 0 * (8 / 7 * (K + L * D) ^ 2 + L) / 6 * |t| ^ 3 := by
  have z : |(0 : ℝ)| ≤ D := by simpa using D0
  have M0 : 0 ≤ K + L * D := (abs_nonneg _).trans (H_le W L0 hK z)
  have g0 := W.g0 0 z
  have d1 : ∀ s, |s| ≤ D → HasDerivAt (fun s => G s - G 0 - G 0 * H 0 * s) (G s * H s - G 0 * H 0) s := fun s hs => by
    exact (((W.hG s hs).sub_const (G 0)).sub ((hasDerivAt_id s).const_mul (G 0 * H 0))).congr_deriv (by rw [mul_one])
  have b1 : ∀ s, |s| ≤ D → |G s * H s - G 0 * H 0| ≤ G 0 * (8 / 7 * (K + L * D) ^ 2 + L) * |s| ^ 1 := fun s hs => by
    have e : G s * H s - G 0 * H 0 = (G s - G 0) * H s + G 0 * (H s - H 0) := by ring
    rw [e, pow_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos g0]
    have q1 := mul_le_mul (G_near W L0 hK h8 D0 s hs) (H_le W L0 hK hs) (abs_nonneg _) (by positivity)
    have q2 := mul_le_mul_of_nonneg_left (W.hH s hs) g0.le
    linarith only [q1, q2]
  have c1 := fun s (hs : |s| ≤ D) => int_pow 1 d1 (by ring) b1 hs
  have d2 : ∀ s, |s| ≤ D → HasDerivAt (fun s => F s - F 0 - G 0 * (s + H 0 * s ^ 2 / 2)) (G s - G 0 - G 0 * H 0 * s) s := fun s hs => by
    have p := (((hasDerivAt_id s).pow 2).const_mul (H 0)).div_const 2
    refine (((W.hF s hs).sub_const (F 0)).sub (((hasDerivAt_id s).add p).const_mul (G 0))).congr_deriv ?_
    simp only [id]; push_cast; ring
  have := int_pow (C := G 0 * (8 / 7 * (K + L * D) ^ 2 + L) / 2) 2 d2 (by simp) (fun s hs => (c1 s hs).trans (le_of_eq (by norm_num))) ht
  exact this.trans (le_of_eq (by push_cast; ring))

/-- The step on numbers: `d = e - H e^2/2` has nearly the residual `e`. -/
private theorem step_num {H K L D e d M : ℝ} (L0 : 0 ≤ L) (D0 : 0 ≤ D) (hK : |H| ≤ K) (hM : M = K + L * D) (h8 : M * D ≤ 1 / 8) (he : 2 * |e| ≤ D)
    (hL : L * D ^ 2 ≤ 1 / 8) (hd : d = e - H * e ^ 2 / 2) :
    |d| ≤ 33 / 32 * |e| ∧ (K ^ 2 + L) * |e| ^ 3 ≤ 1 / 16 * |e| ∧
      (8 / 7 * M ^ 2 + L) / 6 * |d| ^ 3 + |d + H * d ^ 2 / 2 - e| ≤ 6 / 7 * ((K ^ 2 + L) * |e| ^ 3) := by
  have E0 := abs_nonneg e
  have K0 : 0 ≤ K := (abs_nonneg _).trans hK
  have k1 : K * D ≤ 1 / 8 := by
    have := mul_nonneg (mul_nonneg L0 D0) D0
    rw [hM, add_mul] at h8; linarith only [h8, this]
  have k2 : K * |e| ≤ 1 / 16 := by linarith only [mul_le_mul_of_nonneg_left he K0, k1]
  have k3 : (K * |e|) ^ 2 ≤ 1 / 256 := (pow_le_pow_left₀ (by positivity) k2 2).trans (by norm_num)
  have l2 : L * |e| ^ 2 ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) L0
    linarith only [this, hL, mul_pow 2 |e| 2]
  have a1 : |H * e ^ 2 / 2| ≤ K * |e| ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_two]; gcongr
  have a2 : K * |e| ^ 2 ≤ 1 / 16 * |e| := by
    have := mul_le_mul_of_nonneg_right k2 E0; linarith only [this]
  have b1 : |d| ≤ 33 / 32 * |e| := by
    rw [hd]; have := abs_sub e (H * e ^ 2 / 2); linarith only [this, a1, a2]
  have c1 : |d + e| ≤ 65 / 32 * |e| := by linarith only [abs_add_le d e, b1]
  have c2 : |d + H * d ^ 2 / 2 - e| ≤ 65 / 128 * (K ^ 2 * |e| ^ 3) := by
    have i : d + H * d ^ 2 / 2 - e = -(H / 2 * (H * e ^ 2 / 2) * (d + e)) := by
      have : d - e = -(H * e ^ 2 / 2) := by rw [hd]; ring
      linear_combination this + H / 2 * (d + e) * this
    rw [i, abs_neg, abs_mul, abs_mul, abs_div, abs_two]
    refine (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hK (by norm_num)) a1 (abs_nonneg _) (by positivity)) c1 (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))
  have d3 : |d| ^ 3 ≤ 11 / 10 * |e| ^ 3 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) b1 3).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have m2 : M ^ 2 ≤ 3 / 2 * K ^ 2 + 3 / 8 * L := by
    have y := sq_nonneg (K - 2 * (L * D))
    have q := mul_le_mul_of_nonneg_left hL L0
    have i : M ^ 2 = 3 / 2 * K ^ 2 + 3 * (L * (L * D ^ 2)) - 1 / 2 * (K - 2 * (L * D)) ^ 2 := by rw [hM]; ring
    linarith only [i, y, q]
  have e3 : 0 ≤ |e| ^ 3 := by positivity
  refine ⟨b1, ?_, ?_⟩
  · have r1 := mul_le_mul_of_nonneg_right (add_le_add k3 l2) E0
    have i : (K ^ 2 + L) * |e| ^ 3 = ((K * |e|) ^ 2 + L * |e| ^ 2) * |e| := by ring
    rw [i]; linarith only [r1, E0]
  · have w0 : 0 ≤ (8 / 7 * M ^ 2 + L) / 6 := by positivity
    have w1 : (8 / 7 * M ^ 2 + L) / 6 ≤ 2 / 7 * K ^ 2 + 5 / 21 * L := by linarith only [m2]
    have r1 := mul_le_mul w1 d3 (by positivity) (w0.trans w1)
    have r2 := mul_nonneg (sq_nonneg K) e3
    have r3 := mul_nonneg L0 e3
    linarith only [r1, r2, r3, c2]

/-- **The step.** With a residual `G(0) e`, the root is within `(K^2 + L) |e|^3` of `e - H(0) e^2/2`. -/
theorem step2 (W : Flow2 F G H L D) (L0 : 0 ≤ L) (hK : |H 0| ≤ K) (h8 : (K + L * D) * D ≤ 1 / 8) {e : ℝ} (he : 2 * |e| ≤ D) (hL : L * D ^ 2 ≤ 1 / 8) :
    ∃ t, |t| ≤ D ∧ F t = F 0 + G 0 * e ∧ |t - (e - H 0 * e ^ 2 / 2)| ≤ (K ^ 2 + L) * |e| ^ 3 := by
  have D0 : 0 ≤ D := by linarith only [he, abs_nonneg e]
  have z : |(0 : ℝ)| ≤ D := by simpa using D0
  have g0 := W.g0 0 z
  obtain ⟨n1, n2, n3⟩ := step_num L0 D0 hK rfl h8 he hL rfl
  set d := e - H 0 * e ^ 2 / 2 with hd
  set ε := (K ^ 2 + L) * |e| ^ 3 with hε
  have ε0 : 0 ≤ ε := by positivity
  have E0 := abs_nonneg e
  have hdD : |d| + ε ≤ D := by linarith only [n1, n2, he, E0]
  have hin : ∀ x ∈ Set.Icc (d - ε) (d + ε), |x| ≤ D := fun x hx => by
    have h1 := abs_le.1 (le_refl |d|)
    exact abs_le.2 ⟨by linarith only [hx.1, h1.1, hdD], by linarith only [hx.2, h1.2, hdD]⟩
  have low : ∀ t, |t| ≤ D → 6 / 7 * G 0 ≤ G t := fun t ht => by
    have p := (abs_le.1 (G_near W L0 hK h8 D0 t ht)).1
    have M0 : 0 ≤ K + L * D := (abs_nonneg _).trans (H_le W L0 hK z)
    have q := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht M0).trans h8) g0.le
    linarith only [p, q]
  have hv : |F d - (F 0 + G 0 * e)| ≤ 6 / 7 * G 0 * ε := by
    have T := taylor2 W L0 hK h8 D0 (t := d) (by linarith only [hdD, ε0])
    have i : F d - (F 0 + G 0 * e) = (F d - F 0 - G 0 * (d + H 0 * d ^ 2 / 2)) + G 0 * (d + H 0 * d ^ 2 / 2 - e) := by ring
    rw [i]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (G 0), abs_of_pos g0]
    have := mul_le_mul_of_nonneg_left n3 g0.le
    linarith only [T, this]
  have hc : ContinuousOn F (Set.Icc (d - ε) (d + ε)) := fun x hx => (W.hF x (hin x hx)).continuousAt.continuousWithinAt
  have hs : ∀ x ∈ Set.Icc (d - ε) (d + ε), ∀ y ∈ Set.Icc (d - ε) (d + ε), x ≤ y → 6 / 7 * G 0 * (y - x) ≤ F y - F x :=
    (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hc
      (fun x hx => (W.hF x (hin x (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(W.hF x (hin x (interior_subset hx))).deriv]; exact low x (hin x (interior_subset hx)))
  have hm : d ∈ Set.Icc (d - ε) (d + ε) := ⟨by linarith only [ε0], by linarith only [ε0]⟩
  have a := hs _ ⟨le_refl _, by linarith only [ε0]⟩ _ hm hm.1
  have b := hs _ hm _ ⟨by linarith only [ε0], le_refl _⟩ hm.2
  have hv' := abs_le.1 hv
  obtain ⟨t, ht, q⟩ := intermediate_value_Icc (by linarith only [ε0]) hc
    (show F 0 + G 0 * e ∈ Set.Icc (F (d - ε)) (F (d + ε)) from ⟨by linarith only [a, hv'.2], by linarith only [b, hv'.1]⟩)
  exact ⟨t, hin t ht, q, abs_le.2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩⟩

/-! ## For `log I` and for `I` -/

section
variable {f g n m s : ℝ → ℝ} {M N : ℝ}

/-- `log I`: `H = n - g`. -/
theorem Flow.log2 (F : Flow f g n m s D) (hM : ∀ t, |t| ≤ D → m t ≤ M) (hN : ∀ t, |t| ≤ D → g t * |n t - g t| ≤ N) :
    Flow2 f g (fun t => n t - g t) (M + N) D where
  hF := F.hf
  hG := F.hg
  g0 := F.g0
  hH := fun t ht => by
    have := int_pow (C := M + N) 0 (fun s hs => (der2 F hs).sub_const (n 0 - g 0)) (sub_self _) (fun s hs => by
      rw [pow_zero, mul_one]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (F.m0 s hs), abs_mul, abs_of_pos (F.g0 s hs)]
      exact add_le_add (hM s hs) (hN s hs)) ht
    simpa using this

/-- `I = e^f`: `G = g e^f`, `H = n`. -/
theorem Flow.exp2 (F : Flow f g n m s D) (hM : ∀ t, |t| ≤ D → m t ≤ M) :
    Flow2 (fun t => Real.exp (f t)) (fun t => Real.exp (f t) * g t) n M D where
  hF := fun t ht => (F.hf t ht).exp
  hG := fun t ht => ((F.hf t ht).exp.mul (F.hg t ht)).congr_deriv (by ring)
  g0 := fun t ht => mul_pos (Real.exp_pos _) (F.g0 t ht)
  hH := fun t ht => by
    have := int_pow (C := M) 0 (fun s hs => (F.hn s hs).sub_const (n 0)) (sub_self _) (fun s hs => by
      rw [pow_zero, mul_one, abs_neg, abs_of_nonneg (F.m0 s hs)]; exact hM s hs) ht
    simpa using this

/-- Backwards in `t`, for the other side of the root: `1 - I`. -/
theorem Flow2.co (W : Flow2 F G H L D) : Flow2 (fun t => -F (-t)) (fun t => G (-t)) (fun t => -H (-t)) L D where
  hF := fun t ht => by
    have := ((W.hF (-t) (by rwa [abs_neg])).scomp t (hasDerivAt_neg t)).neg
    exact this.congr_deriv (by simp)
  hG := fun t ht => by
    have := (W.hG (-t) (by rwa [abs_neg])).scomp t (hasDerivAt_neg t)
    exact this.congr_deriv (by simp)
  g0 := fun t ht => W.g0 (-t) (by rwa [abs_neg])
  hH := fun t ht => by
    have := W.hH (-t) (by rwa [abs_neg])
    rw [abs_neg] at this
    rwa [neg_zero, ← neg_sub', abs_neg]

end

end Mathri.Special.BetaincInv
