/-
Polynomials near `arsinh` and `arcosh(1 + t)/√t` on cells, certified by their derivatives
(docs/asinhf.md): no value of the function is computed, each cell takes its bound at its lower end
from the cell before.

A polynomial `T` stands for the function on `[c - h, c + h]` in the variable `s = (x - c)/h`,
`-1 ≤ s ≤ 1`.

* `arsinh_cell`: `T'(s) = h/√(1 + x²)` within `δ` when the coefficients of `T'²·(1 + x²) - h²`, a
  polynomial in `s`, add up to at most `δ·h`; so `T` moves away from `arsinh` by at most `2δ` across
  the cell.
* `arcosh_cell`: with `t = w²`, `arcosh(1 + w²) = 2·arsinh(w/√2)` has the derivative `2/√(w² + 2)`, and
  `w·T(t)` has the derivative `2·R`, `R = T/2 + t·T'(t)`; so `w·T` moves away by at most `2δ` times the
  change of `w`, when the coefficients of `R²·(t + 2) - 1` add up to at most `δ`.
-/
module

public import Mathri.Real.ChebBound
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.Real Mathri.Real.Cheb

/-! ## Polynomials -/

/-- The derivative. -/
def pder : List ℚ → List ℚ
  | [] => []
  | _ :: cs => padd cs (0 :: pder cs)

theorem hasDerivAt_pv : ∀ (p : List ℚ) (x : ℝ), HasDerivAt (pv p) (pv (pder p) x) x
  | [], x => hasDerivAt_const x (0 : ℝ)
  | c :: cs, x => by
    have h : HasDerivAt (pv (c :: cs)) (1 * pv cs x + id x * pv (pder cs) x) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_pv cs x)).const_add (c : ℝ)
    refine h.congr_deriv ?_
    simp only [pder, pv_padd, pv_cons, id_eq]; push_cast; ring

/-- The value at a rational. -/
def pvQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * pvQ cs x

theorem pvQ_cast (x : ℚ) : ∀ p : List ℚ, ((pvQ p x : ℚ) : ℝ) = pv p x
  | [] => by simp [pvQ]
  | c :: cs => by simp only [pvQ, pv_cons, ← pvQ_cast x cs]; push_cast; ring

/-- A lower bound on `[-1, 1]`: the constant term less the other coefficients. -/
def plow : List ℚ → ℚ
  | [] => 0
  | c :: cs => c - pabs cs 1

theorem plow_le {s : ℝ} (hs : |s| ≤ 1) : ∀ p, (plow p : ℝ) ≤ pv p s
  | [] => by simp [plow]
  | c :: cs => by
    have h1 : |s| ≤ ((1 : ℚ) : ℝ) := by push_cast; exact hs
    have h := abs_pv_le h1 cs
    have h2 : |s * pv cs s| ≤ pabs cs 1 := by
      rw [abs_mul]
      calc |s| * |pv cs s| ≤ 1 * |pv cs s| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h
    simp only [plow, pv_cons]; push_cast
    linarith only [(abs_le.1 h2).1]

/-- `r·√q` near `h` from `r²·q` near `h²`. -/
private theorem sqrt_near {r q h δ : ℝ} (hr : 0 < r) (hq : 1 ≤ q) (hh : 0 < h)
    (hu : |r * r * q - h * h| ≤ δ * h) : |r - h / √q| ≤ δ := by
  have q0 : 0 < q := by linarith only [hq]
  have s1 : 1 ≤ √q := Real.one_le_sqrt.2 hq
  have s0 : 0 < √q := by linarith only [s1]
  have e : r * r * q - h * h = (r - h / √q) * (√q * (r * √q + h)) := by
    have : √q * √q = q := Real.mul_self_sqrt q0.le
    field_simp
    linear_combination (-(r * r)) * this
  have hp : 0 < r * √q := mul_pos hr s0
  have hk : h ≤ √q * (r * √q + h) := by nlinarith only [s1, hp, hh]
  rw [e, abs_mul, abs_of_pos (lt_of_lt_of_le hh hk)] at hu
  have := (mul_le_mul_of_nonneg_left hk (abs_nonneg (r - h / √q))).trans hu
  exact le_of_mul_le_mul_right this hh

/-! ## `arsinh` -/

/-- The check of a cell of `arsinh`: the sum of the coefficients of `T'²·(1 + x²) - h²`. -/
def asRes (c h : ℚ) (T : List ℚ) : ℚ :=
  pabs (psub (pmul (pmul (pder T) (pder T)) [1 + c * c, 2 * c * h, h * h]) [h * h]) 1

theorem arsinh_cell {c h δ : ℚ} {T : List ℚ} (hh : 0 < h) (hp : 0 < plow (pder T))
    (hr : asRes c h T ≤ δ * h) {s : ℝ} (hs : |s| ≤ 1) :
    |pv T s - Real.arsinh (c + h * s)| ≤ |pv T (-1) - Real.arsinh (c - h)| + 2 * δ := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt
      (fun y => pv T y - Real.arsinh (c + h * y))
      (pv (pder T) y - h / √(1 + (c + h * y) ^ 2)) (Set.Icc (-1) 1) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => (c : ℝ) + h * y) h y := by
      simpa using ((hasDerivAt_id y).const_mul (h : ℝ)).const_add (c : ℝ)
    have h2 := (Real.hasDerivAt_arsinh (c + h * y)).comp y h1
    refine HasDerivWithinAt.congr_deriv (((hasDerivAt_pv T y).sub h2).hasDerivWithinAt) ?_
    rw [div_eq_inv_mul]
  have hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖pv (pder T) y - h / √(1 + (c + h * y) ^ 2)‖ ≤ δ := by
    intro y hy
    have ay : |y| ≤ 1 := abs_le.2 hy
    rw [Real.norm_eq_abs]
    refine sqrt_near ?_ (by linarith only [sq_nonneg ((c : ℝ) + h * y)]) hh' ?_
    · have : (0 : ℝ) < plow (pder T) := by exact_mod_cast hp
      exact this.trans_le (plow_le ay _)
    · have a1 : |y| ≤ ((1 : ℚ) : ℝ) := by push_cast; exact ay
      have := abs_pv_le a1 (psub (pmul (pmul (pder T) (pder T)) [1 + c * c, 2 * c * h, h * h]) [h * h])
      rw [pv_psub, pv_pmul, pv_pmul] at this
      simp only [pv_cons, pv_nil] at this
      push_cast at this
      have hr' : (asRes c h T : ℝ) ≤ δ * h := by exact_mod_cast hr
      refine le_trans (le_of_eq ?_) (this.trans hr')
      congr 1; ring
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc (-1 : ℝ) 1)
    (x := -1) (y := s) (by norm_num) (abs_le.1 hs)
  simp only [Real.norm_eq_abs] at hm
  have h2 : |s - -1| ≤ 2 := by
    obtain ⟨a, b⟩ := abs_le.1 hs
    rw [abs_le]; constructor <;> linarith only [a, b]
  have hδ : (0 : ℝ) ≤ δ := (norm_nonneg _).trans (hb (-1) (by norm_num))
  have h3 := hm.trans (mul_le_mul_of_nonneg_left h2 hδ)
  have h4 := abs_sub_abs_le_abs_sub (pv T s - Real.arsinh (c + h * s))
    (pv T (-1) - Real.arsinh (c + h * -1))
  rw [show (c : ℝ) - h = c + h * -1 by ring]
  linarith only [h3, h4]

/-! ## `arcosh (1 + t) / √t` -/

/-- `arcosh (1 + w²) = 2·arsinh (w/√2)` for `w ≥ 0`. -/
theorem arcosh_eq {w : ℝ} (hw : 0 ≤ w) : Real.arcosh (1 + w ^ 2) = 2 * Real.arsinh (w / √2) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : 0 ≤ 2 * Real.arsinh (w / √2) :=
    mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.2 (div_nonneg hw (Real.sqrt_nonneg _)))
  rw [← Real.arcosh_cosh ha, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, div_pow, h2]
  congr 1; ring

/-- `R = T/2 + t·T'(t)` as a polynomial in `s`, `t = c + h·s`. -/
def acR (c h : ℚ) (T : List ℚ) : List ℚ :=
  padd (psmul (1 / 2) T) (pmul [c / h, 1] (pder T))

/-- The check of a cell of `arcosh`: the sum of the coefficients of `R²·(t + 2) - 1`. -/
def acRes (c h : ℚ) (T : List ℚ) : ℚ :=
  pabs (psub (pmul (pmul (acR c h T) (acR c h T)) [c + 2, h]) [1]) 1

theorem arcosh_cell {c h δ : ℚ} {T : List ℚ} (hh : 0 < h) (hp : 0 < plow (acR c h T))
    (hr : acRes c h T ≤ δ) {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (h1 : (c : ℝ) - h ≤ a ^ 2)
    (h2 : w ^ 2 ≤ c + h) :
    |w * pv T ((w ^ 2 - c) / h) - Real.arcosh (1 + w ^ 2)| ≤
      |a * pv T ((a ^ 2 - c) / h) - Real.arcosh (1 + a ^ 2)| + 2 * δ * (w - a) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hd : ∀ y ∈ Set.Icc a w, HasDerivWithinAt
      (fun y => y * pv T ((y ^ 2 - c) / h) - 2 * Real.arsinh (y / √2))
      (2 * (pv (acR c h T) ((y ^ 2 - c) / h) - 1 / √(y ^ 2 + 2))) (Set.Icc a w) y := by
    intro y _
    have g1 : HasDerivAt (fun y : ℝ => (y ^ 2 - c) / h) (2 * y / h) y := by
      simpa using ((hasDerivAt_pow 2 y).sub_const (c : ℝ)).div_const (h : ℝ)
    have g2 := (hasDerivAt_id y).mul ((hasDerivAt_pv T _).comp y g1)
    have g3 := ((Real.hasDerivAt_arsinh (y / √2)).comp y ((hasDerivAt_id y).div_const √2)).const_mul 2
    refine HasDerivWithinAt.congr_deriv ((g2.sub g3).hasDerivWithinAt) ?_
    have e2 : √(1 + (y / √2) ^ 2) * √2 = √(y ^ 2 + 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    have e3 : (√(1 + (y / √2) ^ 2))⁻¹ * (1 / √2) = 1 / √(y ^ 2 + 2) := by
      rw [← e2]; field_simp
    rw [e3]
    simp only [acR, pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil, id_eq, Function.comp]
    push_cast
    field_simp
    ring
  have hb : ∀ y ∈ Set.Icc a w,
      ‖2 * (pv (acR c h T) ((y ^ 2 - c) / h) - 1 / √(y ^ 2 + 2))‖ ≤ 2 * δ := by
    intro y hy
    have y0 : 0 ≤ y := ha.trans hy.1
    have y1 : (c : ℝ) - h ≤ y ^ 2 := h1.trans (pow_le_pow_left₀ ha hy.1 2)
    have y2 : y ^ 2 ≤ c + h := (pow_le_pow_left₀ y0 hy.2 2).trans h2
    set s := (y ^ 2 - (c : ℝ)) / h with hs
    have ay : |s| ≤ 1 := by
      rw [hs, abs_le]
      constructor
      · rw [le_div_iff₀ hh']; linarith only [y1]
      · rw [div_le_iff₀ hh']; linarith only [y2]
    have ey : y ^ 2 + 2 = c + 2 + h * s := by rw [hs]; field_simp; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine sqrt_near ?_ (by linarith only [sq_nonneg y]) one_pos ?_
    · have : (0 : ℝ) < plow (acR c h T) := by exact_mod_cast hp
      exact this.trans_le (plow_le ay _)
    · have a1 : |s| ≤ ((1 : ℚ) : ℝ) := by push_cast; exact ay
      have := abs_pv_le a1 (psub (pmul (pmul (acR c h T) (acR c h T)) [c + 2, h]) [1])
      rw [pv_psub, pv_pmul, pv_pmul] at this
      simp only [pv_cons, pv_nil] at this
      push_cast at this
      have hr' : (acRes c h T : ℝ) ≤ δ * 1 := by rw [mul_one]; exact_mod_cast hr
      refine le_trans (le_of_eq ?_) (this.trans hr')
      rw [ey]; congr 1; ring
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc a w)
    (x := a) (y := w) (Set.left_mem_Icc.2 haw) (Set.right_mem_Icc.2 haw)
  simp only [Real.norm_eq_abs] at hm
  rw [abs_of_nonneg (by linarith only [haw] : 0 ≤ w - a)] at hm
  rw [arcosh_eq ha, arcosh_eq (ha.trans haw)]
  have h4 := abs_sub_abs_le_abs_sub (w * pv T ((w ^ 2 - c) / h) - 2 * Real.arsinh (w / √2))
    (a * pv T ((a ^ 2 - c) / h) - 2 * Real.arsinh (a / √2))
  linarith only [hm, h4]

end Mathri.Asinh.Tab
