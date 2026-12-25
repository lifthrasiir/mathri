/-
Dawson's integral on the reals, for the kernels of `dawson`, from its differential equation
`F' = 1 - 2x·F` (`hasDerivAt_dawsonR`).

* `barrier`: on `[a, b]`, a function `p` whose residual `p' - 1 + 2s·p` is at most
  `B' + 2s·B` in magnitude, and with `|p a - F a| ≤ B a`, stays within `B` of `F`: the derivative of
  `e^(s²)·(B ± (p - F))` is nonnegative. Every approximation below is certified this way, by a
  check of its residual on rationals.
* `dawSmall n`: the first `n` terms of `Σ_k (-2)^k x^(2k+1)/(2k+1)!!`: `abs_small_sub_le`.
* `dawAsym n`: the first `n` terms of the asymptotic expansion `Σ_k (2k-1)!!/(2^(k+1)·x^(2k+1))`:
  `abs_asym_sub_le`, from a bound at one point on.
* `dawResid c T`: the residual of a polynomial `T` in `h = x - c`: `abs_poly_sub_le`.
-/
module

public import Mathri.Special.Dawson.Spec
public import Mathri.Real.ListPoly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.Real Set

/-! ## The differential equation -/

theorem hasDerivAt_dawsonR (x : ℝ) : HasDerivAt dawsonR (1 - 2 * x * dawsonR x) x := by
  have hc : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  have h1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) (Real.exp (x ^ 2)) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    simpa using ((hasDerivAt_pow 2 x).fun_neg).exp
  have h := h2.mul h1
  refine h.congr_deriv ?_
  have e : Real.exp (-x ^ 2) * Real.exp (x ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold dawsonR
  linear_combination e

theorem dawsonR_zero : dawsonR 0 = 0 := by simp [dawsonR]

theorem dawsonR_neg (x : ℝ) : dawsonR (-x) = -dawsonR x := by
  unfold dawsonR
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun t : ℝ => Real.exp (t ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [neg_sq, intervalIntegral.integral_symm, ← h]; ring

theorem dawsonR_pos {x : ℝ} (hx : 0 < x) : 0 < dawsonR x := by
  unfold dawsonR
  have hc : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  exact mul_pos (Real.exp_pos _)
    (intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable _ _)
      (fun t => Real.exp_pos _) hx)

/-! ## The barrier -/

theorem barrier {a b : ℝ} {p p' B B' : ℝ → ℝ}
    (hp : ∀ s ∈ Icc a b, HasDerivAt p (p' s) s) (hB : ∀ s ∈ Icc a b, HasDerivAt B (B' s) s)
    (hR : ∀ s ∈ Icc a b, |p' s - 1 + 2 * s * p s| ≤ B' s + 2 * s * B s)
    (h0 : |p a - dawsonR a| ≤ B a) {x : ℝ} (hx : x ∈ Icc a b) : |p x - dawsonR x| ≤ B x := by
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 0 ≤ B x + σ * (p x - dawsonR x) := by
    intro σ hσ
    set g : ℝ → ℝ := fun s => Real.exp (s ^ 2) * (B s + σ * (p s - dawsonR s)) with hg
    have hd : ∀ s ∈ Icc a b, HasDerivAt g (Real.exp (s ^ 2) *
        ((B' s + 2 * s * B s) + σ * (p' s - 1 + 2 * s * p s))) s := by
      intro s hs
      have e1 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2)) (Real.exp (s ^ 2) * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).exp
      have e2 := (hB s hs).add (((hp s hs).sub (hasDerivAt_dawsonR s)).const_mul σ)
      refine (e1.mul e2).congr_deriv ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hm : MonotoneOn g (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      have hs' := interior_subset hs
      rw [(hd s hs').deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      obtain ⟨r1, r2⟩ := abs_le.1 (hR s hs')
      rcases hσ with rfl | rfl <;> linarith only [r1, r2]
    have hab : a ≤ b := hx.1.trans hx.2
    have h1 : 0 ≤ g a := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      obtain ⟨r1, r2⟩ := abs_le.1 h0
      rcases hσ with rfl | rfl <;> linarith only [r1, r2]
    have h2 := h1.trans (hm (left_mem_Icc.2 hab) hx hx.1)
    exact nonneg_of_mul_nonneg_right h2 (Real.exp_pos _)
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith only [k1, k2]

/-! ## Near `0` -/

/-- The coefficient `(-2)^k/(2k+1)!!` of `x^(2k+1)`. -/
def smallC : ℕ → ℚ
  | 0 => 1
  | k + 1 => -2 / (2 * k + 3) * smallC k

/-- The first `n` terms of the series, over `x`, in `w = x²`. -/
def smallL (n : ℕ) : List ℚ := (List.range n).map smallC

theorem hasDerivAt_small (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (smallC k : ℝ) * x ^ (2 * k + 1))
      (1 - 2 * x * ∑ k ∈ Finset.range (n + 1), (smallC k : ℝ) * x ^ (2 * k + 1) +
        2 * smallC n * x ^ (2 * n + 2)) x := by
  induction n with
  | zero =>
    have := (hasDerivAt_pow 1 x).const_mul ((smallC 0 : ℚ) : ℝ)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero]
    refine this.congr_deriv ?_
    simp [smallC]; ring
  | succ n ih =>
    have h1 := (hasDerivAt_pow (2 * (n + 1) + 1) x).const_mul ((smallC (n + 1) : ℚ) : ℝ)
    have h2 := ih.add h1
    have e : (fun x : ℝ => ∑ k ∈ Finset.range (n + 1 + 1), (smallC k : ℝ) * x ^ (2 * k + 1)) =
        (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (smallC k : ℝ) * x ^ (2 * k + 1)) +
          fun x : ℝ => (smallC (n + 1) : ℝ) * x ^ (2 * (n + 1) + 1) := by
      funext y; simp only [Pi.add_apply]; rw [Finset.sum_range_succ]
    rw [e]
    refine h2.congr_deriv ?_
    have hc : ((smallC (n + 1) : ℚ) : ℝ) * (2 * n + 3) = -2 * smallC n := by
      simp only [smallC]; push_cast
      have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_range_succ _ (n + 1)]
    push_cast
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add x (2 * n + 2) 2,
      pow_succ x (2 * n + 2)]
    linear_combination x ^ (2 * n + 2) * hc

/-- **The series near `0`**: for `0 ≤ x ≤ X`, within `2·|c_n|·X^(2n+2)·x`. -/
theorem abs_small_sub_le (n : ℕ) {X : ℚ} {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) :
    |x * pv (smallL (n + 1)) (x ^ 2) - dawsonR x| ≤
      ((2 * |smallC n| * X ^ (2 * n + 2) : ℚ) : ℝ) * x := by
  set κ : ℝ := ((2 * |smallC n| * X ^ (2 * n + 2) : ℚ) : ℝ) with hκ
  have hX0 : (0 : ℝ) ≤ X := h0.trans hx
  have hκ0 : 0 ≤ κ := by rw [hκ]; push_cast; positivity
  have h := barrier (a := 0) (b := X)
    (p := fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (smallC k : ℝ) * x ^ (2 * k + 1))
    (B := fun s => κ * s) (B' := fun _ => κ) (fun s _ => hasDerivAt_small n s)
    (fun s _ => by simpa using (hasDerivAt_id s).const_mul κ) (fun s hs => by
      have e : 1 - 2 * s * ∑ k ∈ Finset.range (n + 1), (smallC k : ℝ) * s ^ (2 * k + 1) +
          2 * smallC n * s ^ (2 * n + 2) - 1 +
          2 * s * ∑ k ∈ Finset.range (n + 1), (smallC k : ℝ) * s ^ (2 * k + 1) =
          2 * smallC n * s ^ (2 * n + 2) := by ring
      rw [e, abs_mul, abs_mul, abs_two, abs_of_nonneg (pow_nonneg hs.1 _)]
      have hp := pow_le_pow_left₀ hs.1 hs.2 (2 * n + 2)
      have h1 : 2 * |(smallC n : ℝ)| * s ^ (2 * n + 2) ≤ κ := by
        rw [hκ]; push_cast; exact mul_le_mul_of_nonneg_left hp (by positivity)
      have h2 : 0 ≤ 2 * s * (κ * s) := by have := hs.1; positivity
      linarith only [h1, h2])
    (by simp [dawsonR_zero]) (x := x) ⟨h0, hx⟩
  have e : x * pv (smallL (n + 1)) (x ^ 2) =
      ∑ k ∈ Finset.range (n + 1), (smallC k : ℝ) * x ^ (2 * k + 1) := by
    rw [smallL, pv_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul]; ring
  rw [e]; exact h

/-! ## A polynomial on a cell -/

/-- The derivative of a polynomial. -/
def dpoly : List ℚ → List ℚ
  | [] => []
  | _ :: cs => padd cs (0 :: dpoly cs)

theorem hasDerivAt_dpoly : ∀ (p : List ℚ) (x : ℝ), HasDerivAt (pv p) (pv (dpoly p) x) x
  | [], x => hasDerivAt_const x (0 : ℝ)
  | c :: cs, x => by
    have h : HasDerivAt (pv (c :: cs)) (1 * pv cs x + id x * pv (dpoly cs) x) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_dpoly cs x)).const_add (c : ℝ)
    refine h.congr_deriv ?_
    simp only [dpoly, pv_padd, pv_cons, id_eq]; push_cast; ring

/-- The residual `T' - 1 + 2(c + h)·T`. -/
def dawResid (c : ℚ) (T : List ℚ) : List ℚ :=
  padd (dpoly T) (padd [-1] (pmul [2 * c, 2] T))

theorem pv_dawResid (c : ℚ) (T : List ℚ) (h : ℝ) :
    pv (dawResid c T) h = pv (dpoly T) h - 1 + 2 * (c + h) * pv T h := by
  simp only [dawResid, pv_padd, pv_pmul, pv_cons, pv_nil]; push_cast; ring

/-- **A polynomial on a cell** `[c - r, c + r]`: within `E` of `F` at the left end and with a residual
at most `ε`, it stays within `E + 2r·ε`. -/
theorem abs_poly_sub_le {c r E ε : ℚ} {T : List ℚ} (hcr : 0 ≤ c - r) (hε : pabs (dawResid c T) r ≤ ε)
    (h0 : |pv T (-r) - dawsonR (c - r)| ≤ E) {h : ℝ} (hh : |h| ≤ r) :
    |pv T h - dawsonR (c + h)| ≤ E + 2 * r * ε := by
  have hcr' : (0 : ℝ) ≤ (c : ℝ) - r := by exact_mod_cast hcr
  have hr : (0 : ℝ) ≤ r := (abs_nonneg h).trans hh
  have hE0 : (0 : ℝ) ≤ E := (abs_nonneg _).trans h0
  have hε0 : (0 : ℝ) ≤ ε := by
    have h1 : (0 : ℚ) ≤ pabs (dawResid c T) r := pabs_nonneg (by exact_mod_cast hr) _
    exact_mod_cast h1.trans hε
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  have hb := barrier (a := (c : ℝ) - r) (b := c + r) (p := fun s => pv T (s - c))
    (p' := fun s => pv (dpoly T) (s - c)) (B := fun s => E + ε * (s - (c - r))) (B' := fun _ => ε)
    (fun s _ => by
      have := (hasDerivAt_dpoly T (s - c)).comp s ((hasDerivAt_id s).sub_const (c : ℝ))
      simpa [Function.comp_def] using this)
    (fun s _ => by
      have := (((hasDerivAt_id s).sub_const ((c : ℝ) - r)).const_mul (ε : ℝ)).const_add (E : ℝ)
      simpa using this)
    (fun s hs => by
      have hs1 : |s - c| ≤ r := by rw [abs_le]; constructor <;> linarith only [hs.1, hs.2]
      have e := pv_dawResid c T (s - c)
      rw [show 2 * ((c : ℝ) + (s - c)) = 2 * s by ring] at e
      rw [← e]
      refine (abs_pv_le hs1 _).trans ?_
      have h3 : ((pabs (dawResid c T) r : ℚ) : ℝ) ≤ ε := by exact_mod_cast hε
      have hs0 : 0 ≤ s := hcr'.trans hs.1
      have h4 : 0 ≤ 2 * s * (E + ε * (s - (c - r))) :=
        mul_nonneg (by linarith only [hs0]) (add_nonneg hE0 (mul_nonneg hε0 (by linarith only [hs.1])))
      linarith only [h3, h4])
    (by
      simp only [sub_self, mul_zero, add_zero]
      rwa [show (c : ℝ) - r - c = -r by ring])
    (x := c + h) ⟨by linarith only [h1], by linarith only [h2]⟩
  simp only [add_sub_cancel_left] at hb
  refine hb.trans ?_
  have : (ε : ℝ) * (c + h - (c - r)) ≤ ε * (2 * r) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2]) hε0
  linarith only [this]

/-! ## For large `x` -/

/-- The coefficient `(2k-1)!!/2^(k+1)` of `x^(-(2k+1))`. -/
def asymD : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => (2 * k + 1) / 2 * asymD k

theorem asymD_pos : ∀ k, 0 < asymD k
  | 0 => by norm_num [asymD]
  | k + 1 => by have := asymD_pos k; simp only [asymD]; positivity

/-- The first `n` terms of the expansion. -/
noncomputable def dawAsym (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (asymD k : ℝ) * (x⁻¹) ^ (2 * k + 1)

theorem hasDerivAt_dawAsym (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (dawAsym (n + 1))
      (1 - 2 * x * dawAsym (n + 1) x - (2 * n + 1) * asymD n * (x⁻¹) ^ (2 * n + 2)) x := by
  have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hp : ∀ k : ℕ, HasDerivAt (fun x : ℝ => (asymD k : ℝ) * (x⁻¹) ^ (2 * k + 1))
      (-((2 * k + 1) * asymD k * (x⁻¹) ^ (2 * k + 2))) x := by
    intro k
    have h := ((hasDerivAt_inv hx).fun_pow (2 * k + 1)).const_mul ((asymD k : ℚ) : ℝ)
    refine h.congr_deriv ?_
    rw [Nat.add_sub_cancel, ← inv_pow, pow_add (x⁻¹) (2 * k) 2]; push_cast; ring
  induction n with
  | zero =>
    have h := hp 0
    have e : dawAsym (0 + 1) = fun x : ℝ => (asymD 0 : ℝ) * (x⁻¹) ^ (2 * 0 + 1) := by
      funext y; simp [dawAsym]
    rw [e]
    refine h.congr_deriv ?_
    simp only [asymD]; push_cast
    linear_combination hinv
  | succ n ih =>
    have h2 := ih.add (hp (n + 1))
    have e : dawAsym (n + 1 + 1) = dawAsym (n + 1) +
        fun x : ℝ => (asymD (n + 1) : ℝ) * (x⁻¹) ^ (2 * (n + 1) + 1) := by
      funext y; simp only [dawAsym, Pi.add_apply]; rw [Finset.sum_range_succ]
    have e' : dawAsym (n + 1 + 1) x = dawAsym (n + 1) x +
        (asymD (n + 1) : ℝ) * (x⁻¹) ^ (2 * (n + 1) + 1) := by rw [e]; rfl
    rw [e', e]
    refine h2.congr_deriv ?_
    have hc : ((asymD (n + 1) : ℚ) : ℝ) = (2 * n + 1) / 2 * asymD n := by
      simp only [asymD]; push_cast; ring
    rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring, pow_succ (x⁻¹) (2 * n + 2)]
    push_cast
    rw [hc]
    linear_combination ((2 * n + 1) * (asymD n : ℝ) * (x⁻¹) ^ (2 * n + 2)) * hinv

/-- **The expansion from `X` on**: within `κ/(2x)` for every `x ≥ X ≥ 1` if so at `X`, and if `κ`
covers the residual there. -/
theorem abs_asym_sub_le (n : ℕ) {X κ : ℚ} (hX : 1 ≤ X)
    (hκ : (2 * n + 1) * asymD n * (X⁻¹) ^ (2 * n + 2) ≤ κ / 2)
    (h0 : |dawAsym (n + 1) X - dawsonR X| ≤ κ * (2 * (X : ℝ))⁻¹) {x : ℝ} (hx : X ≤ x) :
    |dawAsym (n + 1) x - dawsonR x| ≤ κ * (2 * x)⁻¹ := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hd0 : (0 : ℝ) < asymD n := by exact_mod_cast asymD_pos n
  have hκ' := (Rat.cast_le (K := ℝ)).2 hκ
  push_cast at hκ'
  have hκ0 : (0 : ℝ) ≤ κ := by
    have : (0 : ℝ) ≤ (2 * n + 1) * asymD n * ((X : ℝ)⁻¹) ^ (2 * n + 2) := by positivity
    linarith only [this, hκ']
  refine barrier (a := (X : ℝ)) (b := x) (p := dawAsym (n + 1))
    (B := fun s => κ * (2 * s)⁻¹) (B' := fun s => -(κ / 2 * (s⁻¹) ^ 2))
    (fun s hs => hasDerivAt_dawAsym n (by linarith only [hs.1, hX1]))
    (fun s hs => ?_) (fun s hs => ?_) h0 (x := x) ⟨hx, le_rfl⟩
  · have hs0 : s ≠ 0 := by have := hs.1; intro h; rw [h] at this; linarith only [this, hX1]
    have h := (hasDerivAt_inv hs0).const_mul ((κ : ℝ) / 2)
    have e : (fun s : ℝ => (κ : ℝ) * (2 * s)⁻¹) = fun s => (κ : ℝ) / 2 * s⁻¹ := by
      funext y; rw [mul_inv]; ring
    rw [e]
    refine h.congr_deriv ?_
    rw [inv_pow]; ring
  · have hs1 : 1 ≤ s := hX1.trans hs.1
    have hs0 : 0 < s := by linarith only [hs1]
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    have e : 1 - 2 * s * dawAsym (n + 1) s - (2 * n + 1) * asymD n * (s⁻¹) ^ (2 * n + 2) - 1 +
        2 * s * dawAsym (n + 1) s = -((2 * n + 1) * asymD n * (s⁻¹) ^ (2 * n + 2)) := by ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    have hi : s⁻¹ ≤ (X : ℝ)⁻¹ := inv_anti₀ (by linarith only [hX1]) hs.1
    have hi1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    have hi0 : 0 ≤ s⁻¹ := (inv_pos.2 hs0).le
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi0 hi (2 * n + 2))
      (by positivity : (0 : ℝ) ≤ (2 * n + 1) * asymD n)
    have h2 : 2 * s * (κ * (2 * s)⁻¹) = κ := by field_simp
    have h3 : κ / 2 * (s⁻¹) ^ 2 ≤ (κ : ℝ) / 2 := by
      have : (s⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hi0 hi1
      have := mul_le_mul_of_nonneg_left this (by linarith only [hκ0] : (0 : ℝ) ≤ κ / 2)
      linarith only [this]
    rw [h2]
    linarith only [hp, hκ', h3]

end Mathri.Special.Dawson
