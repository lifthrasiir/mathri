/-
Bounds on what the binary64 inverse sines and cosines compute with, for `x, y ≥ 0`: the parts
`a + ib = √(1-x+iy)` and `c + id = √(1+x+iy)`, `S = ad + bc = sinh|Im arcsin z|` and
`N = ac + bd = Re √(1-z²)`. Far out `S` is nearly `|z|`, and `N` nearly `y`, relatively (`asS_far`,
`asN_far`), and both come from two roots with only positive terms (`parts_rt`). Then how the inverse tangent and its complement pass an error on (`arctan_ab`,
`acot_ab`).
-/
module

public import Mathri.Complex.Asin.Signs
public import Mathri.Complex.Sqrt.Scale
import Mathri.Complex.Sqrt.Near

@[expose] public section

namespace Mathri.Complex.Asin

open Hypot (norm)
open Mathri.Real (atan2R)

theorem sqRe_sq (u v : ℝ) : sqRe u v ^ 2 = (norm u v + u) / 2 := by
  rw [sqRe_eq]; exact Real.sq_sqrt (by have := (abs_le.1 (abs_le_norm u v)).1; linarith only [this])

theorem sqIm_sq (u v : ℝ) : sqIm u v ^ 2 = (norm u v - u) / 2 := by
  rw [sqIm_eq]; exact Real.sq_sqrt (by have := (abs_le.1 (abs_le_norm u v)).2; linarith only [this])

theorem sqRe_mul_sqIm {u v : ℝ} (hv : 0 ≤ v) : sqRe u v * sqIm u v = v / 2 := by
  have h1 : sqBig u v * sqOth u v = v / 2 := by
    rcases (sqBig_nonneg u v).eq_or_lt with h | h
    · rw [← h, (sqBig_eq_zero h.symm).2]; simp
    · unfold sqOth; rw [abs_of_nonneg hv]; field_simp; ring
  unfold sqRe sqIm
  split_ifs
  · rw [mul_comm]; exact h1
  · exact h1

variable {x y : ℝ}

/-- `|1-z²| = |1-z||1+z|`. -/
private theorem rho_sq (x y : ℝ) : (norm (1 - x) y * norm (1 + x) y) ^ 2 =
    (x ^ 2 + y ^ 2 - 1) ^ 2 + 4 * y ^ 2 := by
  rw [mul_pow, norm_sq, norm_sq]; ring

private theorem rho_nn (x y : ℝ) : 0 ≤ norm (1 - x) y * norm (1 + x) y :=
  mul_nonneg (norm_nonneg' _ _) (norm_nonneg' _ _)

theorem asS_sq (hy : 0 ≤ y) :
    asS x y ^ 2 = (norm (1 - x) y * norm (1 + x) y + (x ^ 2 + y ^ 2 - 1)) / 2 := by
  have h1 := sqRe_sq (1 - x) y
  have h2 := sqIm_sq (1 - x) y
  have h3 := sqRe_sq (1 + x) y
  have h4 := sqIm_sq (1 + x) y
  have h5 := sqRe_mul_sqIm (u := 1 - x) hy
  have h6 := sqRe_mul_sqIm (u := 1 + x) hy
  unfold asS
  have e : (sqRe (1 - x) y * sqIm (1 + x) y + sqIm (1 - x) y * sqRe (1 + x) y) ^ 2 =
      sqRe (1 - x) y ^ 2 * sqIm (1 + x) y ^ 2 + sqIm (1 - x) y ^ 2 * sqRe (1 + x) y ^ 2 +
        2 * (sqRe (1 - x) y * sqIm (1 - x) y) * (sqRe (1 + x) y * sqIm (1 + x) y) := by ring
  rw [e, h1, h2, h3, h4, h5, h6]; ring

theorem asN_sq (x y : ℝ) : asN x y ^ 2 = asS x y ^ 2 + 1 - x ^ 2 := by
  have h1 := sqRe_sq (1 - x) y
  have h2 := sqIm_sq (1 - x) y
  have h3 := sqRe_sq (1 + x) y
  have h4 := sqIm_sq (1 + x) y
  have e : asN x y ^ 2 - asS x y ^ 2 = (sqRe (1 - x) y ^ 2 - sqIm (1 - x) y ^ 2) *
      (sqRe (1 + x) y ^ 2 - sqIm (1 + x) y ^ 2) := by unfold asN asS; ring
  rw [h1, h2, h3, h4] at e
  linear_combination e

/-- `N S = y (|1-z| + |1+z|)/2`. -/
theorem asN_mul_asS (hy : 0 ≤ y) :
    asN x y * asS x y = y / 2 * (norm (1 - x) y + norm (1 + x) y) := by
  have h1 := sqRe_sq (1 - x) y
  have h2 := sqIm_sq (1 - x) y
  have h3 := sqRe_sq (1 + x) y
  have h4 := sqIm_sq (1 + x) y
  have h5 := sqRe_mul_sqIm (u := 1 - x) hy
  have h6 := sqRe_mul_sqIm (u := 1 + x) hy
  have e : asN x y * asS x y =
      (sqRe (1 + x) y * sqIm (1 + x) y) * (sqRe (1 - x) y ^ 2 + sqIm (1 - x) y ^ 2) +
      (sqRe (1 - x) y * sqIm (1 - x) y) * (sqRe (1 + x) y ^ 2 + sqIm (1 + x) y ^ 2) := by
    unfold asN asS; ring
  rw [e, h1, h2, h3, h4, h5, h6]; ring

theorem le_asS (hy : 0 ≤ y) : y ≤ asS x y := by
  refine le_of_sq_le_sq ?_ (asS_nonneg x y)
  have h : 1 - x ^ 2 + y ^ 2 ≤ norm (1 - x) y * norm (1 + x) y := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (rho_nn x y))
    rw [rho_sq]; nlinarith only [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  rw [asS_sq hy]; linarith only [h]

theorem le_asN (hy : 0 ≤ y) : y ≤ asN x y := by
  refine le_of_sq_le_sq ?_ (asN_nonneg x y)
  have h : x ^ 2 + y ^ 2 - 1 ≤ norm (1 - x) y * norm (1 + x) y := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (rho_nn x y))
    rw [rho_sq]; linarith only [sq_nonneg y]
  rw [asN_sq, asS_sq hy]; linarith only [h]

/-- `r² - 1 ≤ S² ≤ r²`. -/
theorem asS_far (hy : 0 ≤ y) : norm x y ^ 2 - 1 ≤ asS x y ^ 2 ∧ asS x y ^ 2 ≤ norm x y ^ 2 := by
  have h1 : x ^ 2 + y ^ 2 - 1 ≤ norm (1 - x) y * norm (1 + x) y := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (rho_nn x y))
    rw [rho_sq]; linarith only [sq_nonneg y]
  have h2 : norm (1 - x) y * norm (1 + x) y ≤ x ^ 2 + y ^ 2 + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [rho_sq]; nlinarith only [sq_nonneg x]
  rw [norm_sq, asS_sq hy]
  constructor <;> linarith only [h1, h2]

/-- `N ≤ y (1 + 4/r)` for `r ≥ 4`. -/
theorem asN_far (hy : 0 ≤ y) (hr : 4 ≤ norm x y) : asN x y ≤ y * (1 + 4 / norm x y) := by
  have h1 := (asS_far (x := x) hy).1
  have h2 := asN_mul_asS (x := x) hy
  have h3 : norm (1 - x) y ≤ norm x y + 1 := by
    have := norm_lip (1 - x) y (-x) y
    have e : norm (-x) y = norm x y := by unfold Hypot.norm; rw [neg_sq]
    rw [e, sub_self, abs_zero, show 1 - x - -x = 1 by ring, abs_one] at this
    linarith only [(abs_le.1 this).2]
  have h4 : norm (1 + x) y ≤ norm x y + 1 := by
    have := norm_lip (1 + x) y x y
    rw [sub_self, abs_zero, show 1 + x - x = 1 by ring, abs_one] at this
    linarith only [(abs_le.1 this).2]
  have hr0 : 0 < norm x y := by linarith only [hr]
  generalize norm x y = r at *
  have hS : r - 1 ≤ asS x y := by
    refine le_of_sq_le_sq ?_ (asS_nonneg x y)
    nlinarith only [h1, hr]
  have hS0 : 0 < asS x y := by linarith only [hS, hr]
  have h5 : asN x y * asS x y ≤ y * (r + 1) := by
    rw [h2]
    have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (show 0 ≤ y / 2 by linarith only [hy])
    linarith only [this]
  have h6 : y * (r + 1) ≤ y * (1 + 4 / r) * asS x y := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by positivity))
    have : 4 / r * r = 4 := div_mul_cancel₀ _ hr0.ne'
    have h7 : 4 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
    linarith only [this, h7]
  exact le_of_mul_le_mul_right (h5.trans h6) hS0

/-! ## `arsinh` far out -/

theorem arsinh_far {t : ℝ} (ht : 1 ≤ t) :
    Real.log (2 * t) ≤ Real.arsinh t ∧ Real.arsinh t ≤ Real.log (2 * t) + 1 / t := by
  have h0 : 0 < t := by linarith
  have h1 : t ≤ √(1 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : √(1 + t ^ 2) ≤ t + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  unfold Real.arsinh
  constructor
  · exact Real.log_le_log (by positivity) (by linarith)
  · have e : 2 * t + 1 = 2 * t * (1 + 1 / (2 * t)) := by field_simp
    refine (Real.log_le_log (by positivity) (show t + √(1 + t ^ 2) ≤ 2 * t + 1 by linarith)).trans ?_
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * t) by positivity)
    have h4 : 1 / (2 * t) ≤ 1 / t := one_div_le_one_div_of_le h0 (by linarith)
    linarith

/-- `arsinh S` for a large `|z|`: `2 arsinh √(|z|/2)`, for `2 log(2√(r/2)) = log(2r)`. -/
theorem arsinh_huge (hy : 0 ≤ y) (hr : 2 ^ 500 ≤ norm x y) :
    |2 * Real.arsinh (√(norm x y / 2)) - Real.arsinh (asS x y)| ≤ 1 / 2 ^ 100 := by
  obtain ⟨h1, h2⟩ := asS_far (x := x) hy
  have h500 : (2 : ℝ) ^ 210 * 2 ≤ 2 ^ 500 := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hr' := h500.trans hr
  have hr0 : 0 < norm x y := lt_of_lt_of_le (by positivity) hr
  have hS0 := asS_nonneg x y
  have hS2 : asS x y ≤ norm x y := le_of_sq_le_sq h2 hr0.le
  clear hr h500
  generalize norm x y = r at *
  generalize asS x y = S at *
  have hr1 : (1 : ℝ) ≤ r := by linarith only [hr', show (1 : ℝ) ≤ 2 ^ 210 * 2 by norm_num]
  have hS1 : r - 1 ≤ S := by
    refine le_of_sq_le_sq ?_ hS0
    nlinarith only [h1, hr1]
  have hS3 : 2 ^ 105 ≤ S := by
    linarith only [hS1, hr', show (2 : ℝ) ^ 105 + 1 ≤ 2 ^ 210 * 2 by norm_num]
  have ht : 2 ^ 105 ≤ √(r / 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith only [hr', show ((2 : ℝ) ^ 105) ^ 2 = 2 ^ 210 by norm_num]
  have h105 : (1 : ℝ) ≤ 2 ^ 105 := by norm_num
  have ht0 : 0 < √(r / 2) := by linarith only [ht, h105]
  obtain ⟨a1, a2⟩ := arsinh_far (t := S) (by linarith only [hS3, h105])
  obtain ⟨b1, b2⟩ := arsinh_far (t := √(r / 2)) (by linarith only [ht, h105])
  have e1 : 2 * Real.log (2 * √(r / 2)) = Real.log (2 * r) := by
    have e : 2 * r = (2 * √(r / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hr0])]; ring
    rw [e, Real.log_pow]; norm_num
  have c1 : 1 / √(r / 2) ≤ 1 / 2 ^ 105 := one_div_le_one_div_of_le (by positivity) ht
  have c2 : 1 / S ≤ 1 / 2 ^ 105 := one_div_le_one_div_of_le (by positivity) hS3
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hS3
  have d1 : Real.log (2 * S) ≤ Real.log (2 * r) :=
    Real.log_le_log (by positivity) (by linarith only [hS2])
  have d2 : Real.log (2 * r) ≤ Real.log (2 * S) + 1 / S := by
    have h : 2 * r ≤ 2 * S * (1 + 1 / S) := by
      have : S * (1 / S) = 1 := by field_simp
      linarith only [this, hS1]
    refine (Real.log_le_log (by positivity) h).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / S by positivity)
    linarith only [this]
  have n1 : 4 * ((1 : ℝ) / 2 ^ 105) ≤ 1 / 2 ^ 100 := by norm_num
  have n2 : (0 : ℝ) < 1 / 2 ^ 105 := by positivity
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2, n1, n2, e1]

/-! ## Errors through the inverse tangent -/

/-- A point between: `m` is within `k t + g` of `t`, so within `g` of one within `k t`. -/
private theorem clamp {m t k g : ℝ} (hg : 0 ≤ g) (hkt : 0 ≤ k * t)
    (h : |m - t| ≤ k * t + g) : ∃ m', |m' - t| ≤ k * t ∧ |m - m'| ≤ g := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total m (t - k * t) with h3 | h3
  · exact ⟨t - k * t, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  rcases le_total (t + k * t) m with h4 | h4
  · exact ⟨t + k * t, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact ⟨m, abs_le.2 ⟨by linarith, by linarith⟩, by simpa using hg⟩

private theorem arctan_lip (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have key : ∀ {a b : ℝ}, b ≤ a → |Real.arctan a - Real.arctan b| ≤ |a - b| := fun {a b} h => by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.arctan_strictMono.monotone h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    have hm : Monotone (fun t : ℝ => t - Real.arctan t) := by
      refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun t => ?_
      have hd : HasDerivAt (fun t : ℝ => t - Real.arctan t) (1 - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
      rw [hd.deriv, sub_nonneg, div_le_one (by positivity)]
      linarith only [sq_nonneg t]
    have := hm h
    simp only at this
    linarith only [this]
  rcases le_total b a with h | h
  · exact key h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key h

theorem arctan_ab {m t k g : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hk1 : k ≤ 1) (hg : 0 ≤ g)
    (h : |m - t| ≤ k * t + g) : |Real.arctan m - Real.arctan t| ≤ k * Real.arctan t + g := by
  obtain ⟨m', h1, h2⟩ := clamp hg (mul_nonneg hk ht) h
  have h3 := concave_rel arctan_concave Real.arctan_zero Real.arctan_strictMono.monotone ht hk hk1
    (z := m') (by rwa [abs_of_nonneg ht])
  rw [abs_of_nonneg (Real.arctan_nonneg.2 ht)] at h3
  have h4 := (arctan_lip m m').trans h2
  have := abs_sub_le (Real.arctan m) (Real.arctan m') (Real.arctan t)
  linarith only [this, h3, h4]

/-- `π/2 - arctan t`. -/
noncomputable def acot (t : ℝ) : ℝ := Real.pi / 2 - Real.arctan t

theorem acot_ab {m t k g : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hk1 : k ≤ 1 / 2 ^ 40) (hg : 0 ≤ g)
    (h : |m - t| ≤ k * t + g) : |acot m - acot t| ≤ (k + 1 / 2 ^ 39 * k) * acot t + g := by
  obtain ⟨m', h1, h2⟩ := clamp hg (mul_nonneg hk ht) h
  have h4 := (arctan_lip m m').trans h2
  have h5 : |acot m' - acot t| ≤ (k + 1 / 2 ^ 39 * k) * acot t := by
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, sub_zero] at h1
      have hm : m' = 0 := by simpa using h1
      have hp : 0 ≤ acot 0 := by unfold acot; rw [Real.arctan_zero]; linarith only [Real.pi_pos]
      rw [hm, ← h0, sub_self, abs_zero]; positivity
    · obtain ⟨g1, g2⟩ := abs_le.1 h1
      have hkt := mul_le_mul_of_nonneg_right hk1 ht
      have hm : 0 < m' := by linarith only [g1, hkt, h0]
      have e : ∀ {s : ℝ}, 0 < s → acot s = Real.arctan s⁻¹ := fun hs =>
        (Real.arctan_inv_of_pos hs).symm
      rw [e hm, e h0]
      have hk2 : k + 1 / 2 ^ 39 * k ≤ 1 := by linarith only [hk1]
      have hr : |m'⁻¹ - t⁻¹| ≤ (k + 1 / 2 ^ 39 * k) * |t⁻¹| := by
        have e2 : m'⁻¹ - t⁻¹ = (t - m') * (m'⁻¹ * t⁻¹) := by field_simp
        rw [e2, abs_mul, abs_of_pos (mul_pos (inv_pos.2 hm) (inv_pos.2 h0)), abs_sub_comm,
          abs_of_pos (inv_pos.2 h0), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 h0).le
        rw [← div_eq_mul_inv, div_le_iff₀ hm]
        refine h1.trans ?_
        have p := mul_le_mul_of_nonneg_left g1 (show 0 ≤ k + 1 / 2 ^ 39 * k by positivity)
        have p2 := mul_le_mul_of_nonneg_left hkt hk
        have p3 := mul_nonneg hk ht
        nlinarith only [p, p2, p3]
      have := concave_rel arctan_concave Real.arctan_zero Real.arctan_strictMono.monotone
        (inv_pos.2 h0).le (by positivity) hk2 hr
      rwa [abs_of_nonneg (Real.arctan_nonneg.2 (inv_pos.2 h0).le)] at this
  have e3 : |acot m - acot m'| = |Real.arctan m - Real.arctan m'| := by
    unfold acot; rw [show Real.pi / 2 - Real.arctan m - (Real.pi / 2 - Real.arctan m') =
      -(Real.arctan m - Real.arctan m') by ring, abs_neg]
  have := abs_sub_le (acot m) (acot m') (acot t)
  rw [e3] at this
  linarith only [this, h4, h5]

private theorem arsinh_lip (a b : ℝ) : |Real.arsinh a - Real.arsinh b| ≤ |a - b| := by
  have key : ∀ {a b : ℝ}, b ≤ a → |Real.arsinh a - Real.arsinh b| ≤ |a - b| := fun {a b} h => by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.arsinh_strictMono.monotone h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    have hm : Monotone (fun t : ℝ => t - Real.arsinh t) := by
      refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arsinh) fun t => ?_
      have hd : HasDerivAt (fun t : ℝ => t - Real.arsinh t) (1 - (√(1 + t ^ 2))⁻¹) t :=
        (hasDerivAt_id' t).sub (Real.hasDerivAt_arsinh t)
      rw [hd.deriv, sub_nonneg]
      refine inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le ?_)
      linarith only [sq_nonneg t]
    have := hm h
    simp only at this
    linarith only [this]
  rcases le_total b a with h | h
  · exact key h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key h

theorem arsinh_ab {m t k g : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hk1 : k ≤ 1) (hg : 0 ≤ g)
    (h : |m - t| ≤ k * t + g) : |Real.arsinh m - Real.arsinh t| ≤ k * Real.arsinh t + g := by
  obtain ⟨m', h1, h2⟩ := clamp hg (mul_nonneg hk ht) h
  have h3 := concave_rel arsinh_concave Real.arsinh_zero Real.arsinh_strictMono.monotone ht hk hk1
    (z := m') (by rwa [abs_of_nonneg ht])
  rw [abs_of_nonneg (Real.arsinh_nonneg_iff.2 ht)] at h3
  have h4 := (arsinh_lip m m').trans h2
  have := abs_sub_le (Real.arsinh m) (Real.arsinh m') (Real.arsinh t)
  linarith only [this, h3, h4]

theorem atan2R_arctan {r s : ℝ} (hs : 0 < s) : atan2R r s = Real.arctan (r / s) := by
  unfold atan2R; rw [ite_eq_left hs]

theorem atan2R_acot {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : atan2R r s = acot (s / r) := by
  unfold acot
  rcases hs.eq_or_lt with h | h
  · rw [← h, zero_div, Real.arctan_zero, sub_zero]
    unfold atan2R; simp [hr]
  · rw [atan2R_arctan h, ← inv_div, Real.arctan_inv_of_pos (div_pos h hr)]

/-! ## The two parts from two roots -/

theorem asN_abs (x y : ℝ) : asN |x| y = asN x y := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]; unfold asN; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem asS_abs (x y : ℝ) : asS |x| y = asS x y := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]; unfold asS; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- `√(|u| + |u + iv|)`, which is `√2` times the larger part of `√(u + iv)`. -/
noncomputable def rt (u v : ℝ) : ℝ := √(|u| + norm u v)

theorem rt_sq (u v : ℝ) : rt u v ^ 2 = |u| + norm u v :=
  Real.sq_sqrt (add_nonneg (abs_nonneg u) (norm_nonneg' u v))

theorem rt_nonneg (u v : ℝ) : 0 ≤ rt u v := Real.sqrt_nonneg _

private theorem rt_eq (u v : ℝ) : rt u v = √2 * sqBig u v := by
  unfold rt sqBig
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1; ring

private theorem oth (u : ℝ) (hy : 0 ≤ y) : sqOth u y = y / (√2 * rt u y) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have e : sqBig u y + sqBig u y = √2 * rt u y := by rw [rt_eq, ← mul_assoc, h2, two_mul]
  unfold sqOth
  rw [abs_of_nonneg hy, e]

private theorem big (u v : ℝ) : sqBig u v = rt u v / √2 := by
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  rw [rt_eq]; field_simp

/-- `(P + y (y/P))/2` for `P = A C`, and `y (A/C + C/A)/2`. -/
noncomputable def mR (A C y : ℝ) : ℝ := (A * C + y * (y / (A * C))) / 2
noncomputable def tR (A C y : ℝ) : ℝ := y * ((A / C + C / A) / 2)

theorem parts_rt (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 < rt (1 - x) y) (hC : 0 < rt (1 + x) y) :
    asN x y = (if 1 < x then tR (rt (1 - x) y) (rt (1 + x) y) y
      else mR (rt (1 - x) y) (rt (1 + x) y) y) ∧
    asS x y = (if 1 < x then mR (rt (1 - x) y) (rt (1 + x) y) y
      else tR (rt (1 - x) y) (rt (1 + x) y) y) := by
  have b1 := big (1 - x) y
  have b2 := big (1 + x) y
  have o1 := oth (1 - x) hy
  have o2 := oth (1 + x) hy
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hn : ¬ 1 + x < 0 := by linarith only [hx]
  unfold asN asS sqRe sqIm mR tR
  rw [ite_eq_right hn, ite_eq_right hn]
  by_cases h : 1 < x
  · have h' : 1 - x < 0 := by linarith only [h]
    rw [ite_eq_left h', ite_eq_left h', ite_eq_left h, ite_eq_left h, b1, b2, o1, o2]
    generalize rt (1 - x) y = A at *
    generalize rt (1 + x) y = C at *
    generalize √2 = q at *
    constructor
    · field_simp; first | (rw [h2]; done) | (rw [h2]; ring)
    · field_simp; first | (rw [h2]; done) | (rw [h2]; ring)
  · have h' : ¬ 1 - x < 0 := by linarith only [h]
    rw [ite_eq_right h', ite_eq_right h', ite_eq_right h, ite_eq_right h, b1, b2, o1, o2]
    generalize rt (1 - x) y = A at *
    generalize rt (1 + x) y = C at *
    generalize √2 = q at *
    constructor
    · field_simp; rw [h2]
    · field_simp; rw [h2]; ring

theorem asN_pos_or (x y : ℝ) : 0 < asN x y ∨ x ≠ 0 := by
  by_cases h : x = 0
  · left
    have h1 := asN_sq x y
    rw [h] at h1 ⊢
    refine lt_of_le_of_ne (asN_nonneg 0 y) fun h0 => ?_
    rw [← h0] at h1
    nlinarith only [h1, sq_nonneg (asS 0 y)]
  · exact .inr h

/-- `atan2(n, x) = π/2 - atan2(x, n)` for `n ≥ 0`. -/
theorem atan2R_comp {x n : ℝ} (hn : 0 ≤ n) (h : 0 < n ∨ x ≠ 0) :
    atan2R n x = Real.pi / 2 - atan2R x n := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have e : atan2R n x = Real.arctan (n / x) + Real.pi := by
      unfold atan2R; rw [ite_eq_right (not_lt.2 hx.le), ite_eq_left hx, ite_eq_left hn]
    have e2 := atan2R_neg_left (r := -x) hn
    rw [neg_neg, atan2R_acot (neg_pos.2 hx) hn] at e2
    rw [e, e2]; unfold acot
    rw [div_neg, Real.arctan_neg]; ring
  · have hn' : 0 < n := h.resolve_right (fun h => h rfl)
    rw [atan2R_zero_left hn]
    unfold atan2R; simp [hn']
  · rw [atan2R_acot hx hn, atan2R_arctan hx]; unfold acot; ring

/-- `Re arccos z` by one inverse tangent. -/
theorem acR_eq (x y : ℝ) :
    2 * atan2R (sqRe (1 - x) y) (sqRe (1 + x) y) = atan2R (asN x y) x := by
  have h1 := (cacosC_parts x y).1
  have h2 := (casinC_parts x y).1
  rw [atan2R_comp (asN_nonneg x y) (asN_pos_or x y), ← h1, ← h2]
  unfold cacosC
  rw [Complex.sub_re, Complex.ofReal_re]

end Mathri.Complex.Asin
