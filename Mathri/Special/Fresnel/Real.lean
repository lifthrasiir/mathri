/-
The Fresnel integrals through auxiliary functions. With `θ = πx²/2` and any differentiable `F`, `G`,

    S(x) + F·cos θ + G·sin θ   has the derivative   r₁·cos θ + r₂·sin θ,
    C(x) - F·sin θ + G·cos θ   has the derivative   r₂·cos θ - r₁·sin θ,
    r₁ = F' + πx·G,   r₂ = G' - πx·F + 1,

so where `r₁` and `r₂` are small both stay near a constant, which is `1/2` for the auxiliary functions
`f` and `g`: `Near F G E x` states that both are within `E` of `1/2`, that is that
`1/2 - F·cos θ - G·sin θ` and `1/2 + F·sin θ - G·cos θ` are within `E` of `S(x)` and `C(x)`.

* `Near.step`: along a bounded interval;
* `Near.change`: from one pair `F`, `G` to another;
* `Near.tail`: from `8` to infinity, for the asymptotic series `tF`, `tG`, whose `r₂` is 0 and whose
  `r₁ = -945/(π⁵x¹⁰)` is integrable.
-/
module

public import Mathri.Special.Fresnel.Spec
public import Mathri.Special.Erfi.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Fresnel

open _root_.Real

theorem hasDerivAt_S (x : ℝ) : HasDerivAt fresnelS (sin (π / 2 * x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => sin (π / 2 * t ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem hasDerivAt_C (x : ℝ) : HasDerivAt fresnelC (cos (π / 2 * x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => cos (π / 2 * t ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem S_zero : fresnelS 0 = 0 := by unfold fresnelS; simp
theorem C_zero : fresnelC 0 = 0 := by unfold fresnelC; simp

private theorem odd_of {f d : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (d x) x)
    (he : ∀ x, d (-x) = d x) (x : ℝ) : f (-x) = -f x := by
  have h : ∀ y, HasDerivAt (fun y => f (-y) + f y) 0 y := fun y => by
    have h1 := (hd (-y)).comp y (hasDerivAt_neg y)
    refine (h1.add (hd y)).congr_deriv ?_
    rw [he]; ring
  have := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0
  simp only [neg_zero, h0, add_zero] at this
  linarith only [this]

theorem fresnel_neg (c : Bool) (x : ℝ) : fresnel c (-x) = -fresnel c x := by
  cases c
  · exact odd_of S_zero hasDerivAt_S (fun x => by rw [neg_sq]) x
  · exact odd_of C_zero hasDerivAt_C (fun x => by rw [neg_sq]) x

theorem fresnel_zero (c : Bool) : fresnel c 0 = 0 := by
  cases c
  · exact S_zero
  · exact C_zero

/-- The two combinations that stay near `1/2`. -/
noncomputable def US (F G : ℝ → ℝ) (x : ℝ) : ℝ :=
  fresnelS x + F x * cos (π / 2 * x ^ 2) + G x * sin (π / 2 * x ^ 2)
noncomputable def UC (F G : ℝ → ℝ) (x : ℝ) : ℝ :=
  fresnelC x - F x * sin (π / 2 * x ^ 2) + G x * cos (π / 2 * x ^ 2)

def Near (F G : ℝ → ℝ) (E x : ℝ) : Prop := |US F G x - 1 / 2| ≤ E ∧ |UC F G x - 1 / 2| ≤ E

private theorem hθ (x : ℝ) : HasDerivAt (fun x : ℝ => π / 2 * x ^ 2) (π * x) x := by
  refine ((hasDerivAt_pow 2 x).const_mul (π / 2)).congr_deriv ?_
  push_cast; ring

theorem hasDerivAt_US {F G : ℝ → ℝ} {F' G' x : ℝ} (hF : HasDerivAt F F' x) (hG : HasDerivAt G G' x) :
    HasDerivAt (US F G) ((F' + π * x * G x) * cos (π / 2 * x ^ 2) +
      (G' - π * x * F x + 1) * sin (π / 2 * x ^ 2)) x := by
  have h := ((hasDerivAt_S x).add (hF.mul (hθ x).cos)).add (hG.mul (hθ x).sin)
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_UC {F G : ℝ → ℝ} {F' G' x : ℝ} (hF : HasDerivAt F F' x) (hG : HasDerivAt G G' x) :
    HasDerivAt (UC F G) ((G' - π * x * F x + 1) * cos (π / 2 * x ^ 2) -
      (F' + π * x * G x) * sin (π / 2 * x ^ 2)) x := by
  have h := ((hasDerivAt_C x).sub (hF.mul (hθ x).sin)).add (hG.mul (hθ x).cos)
  refine h.congr_deriv ?_
  ring

private theorem comb_le {r₁ r₂ c s e₁ e₂ : ℝ} (h1 : |r₁| ≤ e₁) (h2 : |r₂| ≤ e₂) (hc : |c| ≤ 1)
    (hs : |s| ≤ 1) : |r₁ * c + r₂ * s| ≤ e₁ + e₂ := by
  have t := abs_add_le (r₁ * c) (r₂ * s)
  rw [abs_mul, abs_mul] at t
  have a := mul_le_mul h1 hc (abs_nonneg _) ((abs_nonneg _).trans h1)
  have b := mul_le_mul h2 hs (abs_nonneg _) ((abs_nonneg _).trans h2)
  linarith only [t, a, b]

/-- Along `[a, b]`. -/
theorem Near.step {F G F' G' : ℝ → ℝ} {a x e₁ e₂ E : ℝ} (hax : a ≤ x)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hG : ∀ t, HasDerivAt G (G' t) t)
    (h1 : ∀ t ∈ Set.Icc a x, |F' t + π * t * G t| ≤ e₁)
    (h2 : ∀ t ∈ Set.Icc a x, |G' t - π * t * F t + 1| ≤ e₂) (h : Near F G E a) :
    Near F G (E + (e₁ + e₂) * (x - a)) x := by
  have ha : a ∈ Set.Icc a x := Set.left_mem_Icc.2 hax
  have hx : x ∈ Set.Icc a x := Set.right_mem_Icc.2 hax
  have m1 := (convex_Icc a x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := e₁ + e₂)
    (fun t _ => (hasDerivAt_US (hF t) (hG t)).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]
      exact comb_le (h1 t ht) (h2 t ht) (abs_cos_le_one _) (abs_sin_le_one _)) ha hx
  have m2 := (convex_Icc a x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := e₁ + e₂)
    (fun t _ => (hasDerivAt_UC (hF t) (hG t)).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, sub_eq_add_neg, ← mul_neg, add_comm]
      exact comb_le (h1 t ht) (h2 t ht) (by rw [abs_neg]; exact abs_sin_le_one _)
        (abs_cos_le_one _)) ha hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hax)] at m1 m2
  have t1 := abs_sub_le (US F G x) (US F G a) (1 / 2)
  have t2 := abs_sub_le (UC F G x) (UC F G a) (1 / 2)
  exact ⟨by linarith only [t1, m1, h.1], by linarith only [t2, m2, h.2]⟩

/-- From one pair to another at a point. -/
theorem Near.change {F G P Q : ℝ → ℝ} {x e₁ e₂ E : ℝ} (h : Near F G E x)
    (h1 : |P x - F x| ≤ e₁) (h2 : |Q x - G x| ≤ e₂) : Near P Q (E + (e₁ + e₂)) x := by
  have a := comb_le h1 h2 (abs_cos_le_one (π / 2 * x ^ 2)) (abs_sin_le_one (π / 2 * x ^ 2))
  have b := comb_le h2 h1 (abs_cos_le_one (π / 2 * x ^ 2))
    (by rw [abs_neg]; exact abs_sin_le_one (π / 2 * x ^ 2))
  have t1 := abs_add_le ((P x - F x) * cos (π / 2 * x ^ 2) + (Q x - G x) * sin (π / 2 * x ^ 2))
    (US F G x - 1 / 2)
  have t2 := abs_add_le ((Q x - G x) * cos (π / 2 * x ^ 2) + (P x - F x) * -sin (π / 2 * x ^ 2))
    (UC F G x - 1 / 2)
  constructor
  · have e : US P Q x - 1 / 2 = (P x - F x) * cos (π / 2 * x ^ 2) +
        (Q x - G x) * sin (π / 2 * x ^ 2) + (US F G x - 1 / 2) := by unfold US; ring
    rw [e]; linarith only [t1, a, h.1]
  · have e : UC P Q x - 1 / 2 = (Q x - G x) * cos (π / 2 * x ^ 2) +
        (P x - F x) * -sin (π / 2 * x ^ 2) + (UC F G x - 1 / 2) := by unfold UC; ring
    rw [e]; linarith only [t2, b, h.2]

/-! ## The tail -/

/-- The asymptotic series of the auxiliary functions. -/
noncomputable def tF (x : ℝ) : ℝ := 1 / (π * x) - 3 / (π ^ 3 * x ^ 5) + 105 / (π ^ 5 * x ^ 9)
noncomputable def tG (x : ℝ) : ℝ := 1 / (π ^ 2 * x ^ 3) - 15 / (π ^ 4 * x ^ 7)

private theorem hinv (k : ℝ) {p : ℝ} (hp : p ≠ 0) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => k / (p * x ^ (n + 1))) (-(k * (n + 1)) / (p * x ^ (n + 2))) x := by
  have h := (hasDerivAt_const x k).div ((hasDerivAt_pow (n + 1) x).const_mul p)
    (mul_ne_zero hp (pow_ne_zero _ hx))
  refine h.congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- **From `8` to infinity**, with the integral `105/(π⁵·8⁹) < 2^-28` of `r₁`. -/
theorem Near.tail {E x : ℝ} (hx : 8 ≤ x) (h : Near tF tG E 8) : Near tF tG (E + 1 / 2 ^ 28) x := by
  have hπ : π ≠ 0 := pi_pos.ne'
  have dF : ∀ t : ℝ, 8 ≤ t → HasDerivAt tF (-1 / (π * t ^ 2) + 15 / (π ^ 3 * t ^ 6) -
      945 / (π ^ 5 * t ^ 10)) t := fun t ht => by
    have h0 : t ≠ 0 := by linarith only [ht]
    have a := ((hinv 1 hπ 0 h0).sub (hinv 3 (pow_ne_zero 3 hπ) 4 h0)).add
      (hinv 105 (pow_ne_zero 5 hπ) 8 h0)
    have e : tF = fun x : ℝ => 1 / (π * x ^ (0 + 1)) - 3 / (π ^ 3 * x ^ (4 + 1)) +
        105 / (π ^ 5 * x ^ (8 + 1)) := by funext y; unfold tF; norm_num
    rw [e]
    refine a.congr_deriv ?_
    push_cast; norm_num; ring
  have dG : ∀ t : ℝ, 8 ≤ t → HasDerivAt tG (-3 / (π ^ 2 * t ^ 4) + 105 / (π ^ 4 * t ^ 8)) t :=
    fun t ht => by
      have h0 : t ≠ 0 := by linarith only [ht]
      have a := (hinv 1 (pow_ne_zero 2 hπ) 2 h0).sub (hinv 15 (pow_ne_zero 4 hπ) 6 h0)
      refine a.congr_deriv ?_
      push_cast; norm_num; ring
  have r1 : ∀ t : ℝ, 8 ≤ t → (-1 / (π * t ^ 2) + 15 / (π ^ 3 * t ^ 6) - 945 / (π ^ 5 * t ^ 10)) +
      π * t * tG t = -(945 / (π ^ 5 * t ^ 10)) := fun t ht => by
    have h0 : t ≠ 0 := by linarith only [ht]
    unfold tG; field_simp; ring
  have r2 : ∀ t : ℝ, 8 ≤ t → (-3 / (π ^ 2 * t ^ 4) + 105 / (π ^ 4 * t ^ 8)) - π * t * tF t + 1 = 0 :=
    fun t ht => by
      have h0 : t ≠ 0 := by linarith only [ht]
      unfold tF; field_simp; ring
  have dB : ∀ t : ℝ, 8 ≤ t → HasDerivAt (fun x : ℝ => 105 / (π ^ 5 * x ^ (8 + 1)))
      (-(945 / (π ^ 5 * t ^ 10))) t := fun t ht => by
    refine (hinv 105 (pow_ne_zero 5 hπ) 8 (by linarith only [ht])).congr_deriv ?_
    push_cast; norm_num; ring
  -- a function whose derivative is at most `945/(π⁵t¹⁰)`
  have key : ∀ {U d : ℝ → ℝ}, (∀ t : ℝ, 8 ≤ t → HasDerivAt U (d t) t) →
      (∀ t : ℝ, 8 ≤ t → |d t| ≤ 945 / (π ^ 5 * t ^ 10)) → |U x - U 8| ≤ 1 / 2 ^ 28 := by
    intro U d hU hd
    have hI : ∀ t ∈ interior (Set.Ici (8 : ℝ)), (8 : ℝ) ≤ t := fun t ht => interior_subset ht
    have m1 : AntitoneOn (fun x => U x + 105 / (π ^ 5 * x ^ (8 + 1))) (Set.Ici 8) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 8)
        (fun t ht => ((hU t ht).add (dB t ht)).continuousAt.continuousWithinAt)
        (fun t ht => ((hU t (hI t ht)).add (dB t (hI t ht))).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have := ((hU t (hI t ht)).add (dB t (hI t ht))).deriv
      refine (le_of_eq this).trans ?_
      linarith only [(abs_le.1 (hd t (hI t ht))).2]
    have m2 : MonotoneOn (fun x => U x - 105 / (π ^ 5 * x ^ (8 + 1))) (Set.Ici 8) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 8)
        (fun t ht => ((hU t ht).sub (dB t ht)).continuousAt.continuousWithinAt)
        (fun t ht => ((hU t (hI t ht)).sub (dB t (hI t ht))).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have := ((hU t (hI t ht)).sub (dB t (hI t ht))).deriv
      refine le_trans ?_ (ge_of_eq this)
      linarith only [(abs_le.1 (hd t (hI t ht))).1]
    have a1 := m1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    have a2 := m2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    simp only at a1 a2
    have hp5 : (300 : ℝ) ≤ π ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num) (pi_gt_d2.le) 5
      refine le_trans (by norm_num) this
    have b0 : 0 ≤ 105 / (π ^ 5 * x ^ (8 + 1)) := by positivity
    have b1 : 105 / (π ^ 5 * (8 : ℝ) ^ (8 + 1)) ≤ 1 / 2 ^ 28 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num; linarith only [hp5]
    rw [abs_le]; constructor <;> linarith only [a1, a2, b0, b1]
  have hle : ∀ t : ℝ, 8 ≤ t → 0 ≤ 945 / (π ^ 5 * t ^ 10) := fun t ht => by positivity
  have n1 := key (fun t ht => hasDerivAt_US (dF t ht) (dG t ht)) (fun t ht => by
    rw [r1 t ht, r2 t ht]
    have := comb_le (r₁ := -(945 / (π ^ 5 * t ^ 10))) (r₂ := 0) (e₂ := 0)
      (by rw [abs_neg, abs_of_nonneg (hle t ht)]) (by rw [abs_zero])
      (abs_cos_le_one (π / 2 * t ^ 2)) (abs_sin_le_one (π / 2 * t ^ 2))
    linarith only [this])
  have n2 := key (fun t ht => hasDerivAt_UC (dF t ht) (dG t ht)) (fun t ht => by
    rw [r1 t ht, r2 t ht, zero_mul, zero_sub, abs_neg, abs_mul, abs_neg, abs_of_nonneg (hle t ht)]
    exact mul_le_of_le_one_right (hle t ht) (abs_sin_le_one _))
  have t1 := abs_sub_le (US tF tG x) (US tF tG 8) (1 / 2)
  have t2 := abs_sub_le (UC tF tG x) (UC tF tG 8) (1 / 2)
  exact ⟨by linarith only [t1, n1, h.1], by linarith only [t2, n2, h.2]⟩

end Mathri.Special.Fresnel
