/-
How the relative error of an argument passes through `arsinh`, `log(1 + ·)` and `arctan` on
`[0, ∞)`: each vanishes at `0`, grows with slope at most `1`, and its slope falls, so it is
subhomogeneous (`SubHom`: `c·f(t) ≤ f(c·t)` for `0 ≤ c ≤ 1`). A relative error `ε` of the argument is
then a relative error of at most `ε` of the result (`SubHom.err`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Real

/-- Monotone and subhomogeneous on `[0, ∞)`, and `0` at `0`. -/
structure SubHom (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → f a ≤ f b
  sub : ∀ {c t : ℝ}, 0 ≤ c → c ≤ 1 → 0 ≤ t → c * f t ≤ f (c * t)

theorem SubHom.nonneg {f : ℝ → ℝ} (h : SubHom f) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have := h.mono le_rfl ht; rwa [h.zero] at this

/-- **A relative error of the argument is no larger in the result.** -/
theorem SubHom.err {f : ℝ → ℝ} (h : SubHom f) {t t' ε : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (he : |t' - t| ≤ ε * t) : |f t' - f t| ≤ ε * f t := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have ht' : 0 ≤ t' := by
    have := mul_le_mul_of_nonneg_right h1 ht; linarith only [this, e1]
  have a1 := h.sub (c := 1 - ε) (by linarith only [h1]) (by linarith only [h0]) ht
  have a2 := h.mono (a := (1 - ε) * t) (b := t') (mul_nonneg (by linarith only [h1]) ht)
    (by linarith only [e1])
  have hp : 0 < 1 + ε := by linarith only [h0]
  have a3 := h.sub (c := (1 + ε)⁻¹) (t := (1 + ε) * t) (inv_nonneg.2 hp.le)
    (inv_le_one_of_one_le₀ (by linarith only [h0])) (mul_nonneg hp.le ht)
  rw [inv_mul_cancel_left₀ hp.ne', inv_mul_le_iff₀ hp] at a3
  have a4 := h.mono ht' (show t' ≤ (1 + ε) * t by linarith only [e2])
  rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4]

/-- From the derivative: `0 ≤ g`, falling. -/
theorem subHom_of_deriv {f g : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ t, 0 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (ha : ∀ a b, 0 ≤ a → a ≤ b → g b ≤ g a) : SubHom f where
  zero := h0
  mono := by
    intro a b h1 h2
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
      (Set.mem_Ici.2 h1) (Set.mem_Ici.2 (h1.trans h2)) h2
    · rw [interior_Ici] at ht; exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht; rw [(hd t (le_of_lt ht)).deriv]; exact hg t (le_of_lt ht)
  sub := by
    intro c t hc hc1 ht
    have hD : ∀ s, 0 ≤ s → HasDerivAt (fun s => f (c * s) - c * f s) (g (c * s) * c - c * g s) s := by
      intro s hs
      have h1 : HasDerivAt (fun s : ℝ => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
      exact ((hd (c * s) (mul_nonneg hc hs)).comp s h1).sub ((hd s hs).const_mul c)
    have := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (f := fun s => f (c * s) - c * f s)
      (fun s hs => (hD s hs).continuousAt.continuousWithinAt) (fun s hs => by
        rw [interior_Ici] at hs; exact (hD s (le_of_lt hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        have hs' : 0 ≤ s := le_of_lt hs
        rw [(hD s hs').deriv]
        have := ha (c * s) s (mul_nonneg hc hs') (mul_le_of_le_one_left hs' hc1)
        have := mul_le_mul_of_nonneg_left this hc
        linarith only [this]) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [mul_zero, h0, sub_zero] at this
    linarith only [this]

theorem subHom_arsinh : SubHom Real.arsinh :=
  subHom_of_deriv Real.arsinh_zero (fun t _ => Real.hasDerivAt_arsinh t) (fun _ _ => by positivity)
    (fun a b h h' => by
      have := mul_self_le_mul_self h h'
      exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith only [this])))

theorem subHom_arctan : SubHom Real.arctan :=
  subHom_of_deriv Real.arctan_zero (fun t _ => Real.hasDerivAt_arctan t) (fun _ _ => by positivity)
    (fun a b h h' => by
      have := mul_self_le_mul_self h h'
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [this]))

theorem subHom_log1p : SubHom (fun t => Real.log (1 + t)) :=
  subHom_of_deriv (g := fun t => 1 / (1 + t)) (by simp)
    (fun t ht => ((hasDerivAt_id t).const_add 1).log (by simp only [id]; positivity))
    (fun _ _ => by positivity)
    (fun a b h h' => one_div_le_one_div_of_le (by positivity) (by linarith only [h']))

end Mathri.Real
