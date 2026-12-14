/-
The polynomial of the binary64 `asin_p0` and `acos_p0` on the square-root reduction: for
`|z| ≤ 1/2`, `arcsin z` is within `(11/10)·2^-57·|z|` of `z + z³·P(z²)` (`sq_approx`), `P` the
binary64 coefficients `sqP` of `Mathri.Atan.F64.P0.SqData`.

`T(z) = z·A(z²)`, `A = 1 + v/6 + v²·(c₁ + …)` (`sqA`), has the derivative `D(z²)` (`sqDer`), and the
kernel's checks give `|D(v) - (1 - v)^(-1/2)| ≤ ε = 3·2^-59` on `[0, 1/4]`; by the mean value
theorem `|arcsin z - T(z)| ≤ ε·z`. `T` differs from the program's polynomial only in `c₀ = RN(1/6)`,
by `z³/(3·2^55)`.
-/
module

public import Mathri.Atan.F64.P0.SqData
import Mathri.Atan.F64.P0.SqCertA
import Mathri.Atan.F64.P0.SqCertB
public import Mathri.Real.Tanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh Mathri.Atan.F64.P0.SqData Mathri.Atan.F64.P0.SqCertA Mathri.Atan.F64.P0.SqCertB

/-- `D` with `d/dz (z·hb l (z²)) = sqDer l (z²)` (`sq_hasDeriv`). -/
noncomputable def sqDer : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: as, v => a + v * (2 * hb as v + sqDer as v)

theorem sq_hasDeriv (l : List ℚ) (z : ℝ) :
    HasDerivAt (fun t => t * hb l (t ^ 2)) (sqDer l (z ^ 2)) z := by
  induction l generalizing z with
  | nil =>
    simp only [hb, sqDer, mul_zero]; exact hasDerivAt_const z 0
  | cons a as ih =>
    have e : (fun t : ℝ => t * hb (a :: as) (t ^ 2)) =
        fun t => (a : ℝ) * t + t ^ 2 * (t * hb as (t ^ 2)) := by
      funext t; simp only [hb]; ring
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => (a : ℝ) * t) (a : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul (a : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have h3 := h1.add (h2.mul (ih z))
    convert h3 using 1
    simp only [sqDer]; ring

private theorem sqDer_eq (v : ℝ) : zev sqR v = 2 ^ 60 * sqDer sqA v := by
  simp only [sqR, sqA, sqT, sqDer, hb, zev]; push_cast; ring

/-- A polynomial checked nonnegative on the boxes of `[0, 2n/2^m] = [0, 1/4]` is nonnegative there. -/
theorem sq_box (p : List ℤ) {m n : ℕ} (hn : 0 < n) (h : zboxes (zscale m p) n = true)
    (hmn : (2 * n / 2 ^ m : ℝ) = 1 / 4) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) : 0 ≤ zev p v :=
  zpos hn h h0 (by rw [hmn]; exact h1)

/-- The derivative is within `3·2^-59` of `(1 - v)^(-1/2)` on `[0, 1/4]`. -/
private theorem sq_der {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) :
    |1 / √(1 - v) - sqDer sqA v| ≤ 3 / 2 ^ 59 := by
  have hA := sq_box _ (by norm_num) sqPA_ok (by norm_num) h0 h1
  have hB := sq_box _ (by norm_num) sqPB_ok (by norm_num) h0 h1
  have hC := sq_box _ (by norm_num) sqPC_ok (by norm_num) h0 h1
  simp only [sqPA, sqPB, sqPC, zev_add, zev_mul, zev, sqE, sqDer_eq] at hA hB hC
  push_cast at hA hB hC
  set D := sqDer sqA v
  have hv : 0 < 1 - v := by linarith only [h1]
  set s := √(1 - v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hv
  have hss : s * s = 1 - v := Real.mul_self_sqrt hv.le
  -- `(D - ε)²·s² ≤ 1 ≤ (D + ε)²·s²`, `D + ε ≥ 0`
  have eA : (D - 3 / 2 ^ 59) ^ 2 * (s * s) ≤ 1 := by
    rw [hss]; nlinarith only [hA]
  have eB : 1 ≤ (D + 3 / 2 ^ 59) ^ 2 * (s * s) := by
    rw [hss]; nlinarith only [hB]
  have eC : 0 ≤ D + 3 / 2 ^ 59 := by nlinarith only [hC]
  have k1 : (D - 3 / 2 ^ 59) * s ≤ 1 := by
    have : ((D - 3 / 2 ^ 59) * s) ^ 2 ≤ 1 := by nlinarith only [eA]
    nlinarith only [this]
  have k2 : 1 ≤ (D + 3 / 2 ^ 59) * s := by
    have : 1 ≤ ((D + 3 / 2 ^ 59) * s) ^ 2 := by nlinarith only [eB]
    have : 0 ≤ (D + 3 / 2 ^ 59) * s := mul_nonneg eC hs0.le
    nlinarith only [this, ‹1 ≤ ((D + 3 / 2 ^ 59) * s) ^ 2›]
  have l1 : D - 3 / 2 ^ 59 ≤ 1 / s := (le_div_iff₀ hs0).2 k1
  have l2 : 1 / s ≤ D + 3 / 2 ^ 59 := (div_le_iff₀ hs0).2 k2
  rw [abs_le]; constructor <;> linarith only [l1, l2]

/-- `arcsin z` within `ε·z` of `T(z)` on `[0, 1/2]`. -/
private theorem sq_ideal {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    |Real.arcsin z - z * hb sqA (z ^ 2)| ≤ 3 / 2 ^ 59 * z := by
  set g : ℝ → ℝ := fun t => Real.arcsin t - t * hb sqA (t ^ 2)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivWithinAt g (1 / √(1 - t ^ 2) - sqDer sqA (t ^ 2)) (Set.Icc 0 z) t := by
    intro t ht
    have ht1 : t < 1 := by linarith only [ht.2, h1]
    have ht0 : -1 < t := by linarith only [ht.1]
    exact ((Real.hasDerivAt_arcsin ht0.ne' ht1.ne).sub (sq_hasDeriv sqA t)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖1 / √(1 - t ^ 2) - sqDer sqA (t ^ 2)‖ ≤ 3 / 2 ^ 59 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact sq_der (sq_nonneg t) (by nlinarith only [ht.1, ht.2, h1])
  have := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
  simp only [g, Real.arcsin_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg h0] at this
  exact this

/-- **The polynomial**: within `(11/10)·2^-57·|z|` of `arcsin z` on `[-1/2, 1/2]`. -/
theorem sq_approx {z : ℝ} (h : |z| ≤ 1 / 2) :
    |Real.arcsin z - (z + z ^ 3 * hb sqP (z ^ 2))| ≤ 11 / 10 / 2 ^ 57 * |z| := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |Real.arcsin t - (t + t ^ 3 * hb sqP (t ^ 2))| ≤ 11 / 10 / 2 ^ 57 * t := by
    intro t h0 h1
    have hi := sq_ideal h0 h1
    have e : t * hb sqA (t ^ 2) =
        t + t ^ 3 * hb sqP (t ^ 2) + t ^ 3 * (1 / 6 - 6004799503160661 / 2 ^ 55) := by
      simp only [sqA, sqP, hb]; push_cast; ring
    rw [e] at hi
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
    have h3 : t ^ 3 ≤ t / 4 := by
      have := mul_le_mul_of_nonneg_left ht2 h0
      rw [show t ^ 3 = t * t ^ 2 by ring]; linarith only [this]
    have h30 : 0 ≤ t ^ 3 := by positivity
    have := abs_le.1 hi
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, h3, h30, h0]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h ⊢; exact key z hz h
  · have k := key (-z) (by linarith only [hz]) (by rw [abs_of_nonpos hz] at h; exact h)
    rw [abs_of_nonpos hz, Real.arcsin_neg, neg_sq] at *
    rw [show -Real.arcsin z - (-z + (-z) ^ 3 * hb sqP (z ^ 2)) =
      -(Real.arcsin z - (z + z ^ 3 * hb sqP (z ^ 2))) by ring, abs_neg] at k
    exact k

end Mathri.Atan
