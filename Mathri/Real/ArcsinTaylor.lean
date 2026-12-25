/-
`arcsin` near zero to the third order: for `0 < t ≤ 2^-12`,
`t + t³/6 ≤ arcsin t ≤ t + t³/6 + t⁵/10`, from the Taylor polynomial of `sin` of degree 4; and to the
seventh order for `|t| ≤ 2^-6`, from the derivative (`arcsin_taylor7`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathri.Real.SinTaylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import FloatLib.Numerics.Enclosure.Trigonometric.SinCosProof

@[expose] public section

open _root_.Real Finset

namespace Mathri.Real

/-- `|sin y - (y - y³/6)| ≤ |y|⁵/120`. -/
theorem abs_sin_sub_cube_le (y : ℝ) : |Real.sin y - (y - y ^ 3 / 6)| ≤ |y| ^ 5 / 120 := by
  have h := abs_sin_sub_taylor_le y 4
  have e : ∑ i ∈ range (4 + 1), iteratedDeriv i Real.sin 0 * y ^ i / (i.factorial : ℝ) =
      y - y ^ 3 / 6 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
    ring
  rw [e] at h
  simpa [Nat.factorial] using h

/-- `y ≤ arcsin t` from `sin y ≤ t`, and `arcsin t ≤ y` from `t ≤ sin y`, for `0 ≤ y ≤ 1`. -/
private theorem arcsin_cmp {t y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Real.sin y ≤ t → y ≤ arcsin t) ∧ (t ≤ Real.sin y → arcsin t ≤ y) := by
  have hpi := pi_gt_three
  have e := arcsin_sin (x := y) (by linarith only [hy0, hpi]) (by linarith only [hy1, hpi])
  exact ⟨fun h => e ▸ arcsin_le_arcsin h, fun h => e ▸ arcsin_le_arcsin h⟩

/-- The lower bound's polynomial: `s = t²`, `Y = 1 + s/6`. -/
private theorem lo_poly {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2 ^ 24) :
    1 + s / 6 - s * (1 + s / 6) ^ 3 / 6 + s ^ 2 * (1 + s / 6) ^ 5 / 120 ≤ 1 := by
  have c3 : 1 + s / 2 ≤ (1 + s / 6) ^ 3 := by nlinarith only [h0, sq_nonneg s, pow_nonneg h0 3]
  have c5 : (1 + s / 6) ^ 5 ≤ 2 := by
    have : 1 + s / 6 ≤ 1 + 1 / 8 := by linarith only [h1]
    calc (1 + s / 6) ^ 5 ≤ (1 + 1 / 8) ^ 5 := pow_le_pow_left₀ (by positivity) this 5
      _ ≤ 2 := by norm_num
  have a : s * (1 + s / 2) ≤ s * (1 + s / 6) ^ 3 := mul_le_mul_of_nonneg_left c3 h0
  have b : s ^ 2 * (1 + s / 6) ^ 5 ≤ s ^ 2 * 2 := mul_le_mul_of_nonneg_left c5 (sq_nonneg s)
  nlinarith only [a, b, sq_nonneg s]

/-- The upper bound's polynomial: `s = t²`, `Y = 1 + s/6 + s²/10`. -/
private theorem hi_poly {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2 ^ 24) :
    1 ≤ (1 + s / 6 + s ^ 2 / 10) - s * (1 + s / 6 + s ^ 2 / 10) ^ 3 / 6 -
      s ^ 2 * (1 + s / 6 + s ^ 2 / 10) ^ 5 / 120 := by
  set a := s / 6 + s ^ 2 / 10 with ha
  have ha0 : 0 ≤ a := by positivity
  have hs1 : s ≤ 1 / 100 := by linarith only [h1]
  have ha1 : a ≤ s / 5 := by
    have : s ^ 2 ≤ s * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hs1 h0
    rw [ha]; linarith only [this, h0]
  have c3 : (1 + a) ^ 3 ≤ 1 + 3 * a + 4 * a ^ 2 := by
    have : a ≤ 1 / 3 := by linarith only [ha1, hs1]
    nlinarith only [ha0, this, sq_nonneg a, mul_nonneg ha0 (sq_nonneg a)]
  have c5 : (1 + a) ^ 5 ≤ 101 / 100 := by
    have : 1 + a ≤ 1 + 1 / 2 ^ 20 := by linarith only [ha1, h1]
    calc (1 + a) ^ 5 ≤ (1 + 1 / 2 ^ 20) ^ 5 := pow_le_pow_left₀ (by positivity) this 5
      _ ≤ 101 / 100 := by norm_num
  have e : 1 + s / 6 + s ^ 2 / 10 = 1 + a := by rw [ha]; ring
  rw [e]
  have b3 : s * (1 + a) ^ 3 ≤ s * (1 + 3 * a + 4 * a ^ 2) := mul_le_mul_of_nonneg_left c3 h0
  have b5 : s ^ 2 * (1 + a) ^ 5 ≤ s ^ 2 * (101 / 100) :=
    mul_le_mul_of_nonneg_left c5 (sq_nonneg s)
  have a2 : a ^ 2 ≤ s ^ 2 / 25 := by nlinarith only [ha0, ha1]
  have b2 : s * a ^ 2 ≤ s * (s ^ 2 / 25) := mul_le_mul_of_nonneg_left a2 h0
  have s3 : s ^ 3 ≤ s ^ 2 / 100 := by nlinarith only [h0, hs1, sq_nonneg s]
  have e3 : s * (1 + 3 * a + 4 * a ^ 2) = s + s ^ 2 / 2 + 3 * s ^ 3 / 10 + 4 * (s * a ^ 2) := by
    rw [ha]; ring
  have e4 : s * (s ^ 2 / 25) = s ^ 3 / 25 := by ring
  have e1 : 1 + a = 1 + s / 6 + s ^ 2 / 10 := by rw [ha]; ring
  rw [e1]
  rw [e1] at b3 b5
  linarith only [b3, b5, b2, s3, e3, e4, sq_nonneg s]

/-- **`arcsin` to the third order**: `t + t³/6 ≤ arcsin t ≤ t + t³/6 + t⁵/10` for
`0 < t ≤ 2^-12`. -/
theorem arcsin_taylor3 {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 4096) :
    t + t ^ 3 / 6 ≤ arcsin t ∧ arcsin t ≤ t + t ^ 3 / 6 + t ^ 5 / 10 := by
  have hs0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hs1 : t ^ 2 ≤ 1 / 2 ^ 24 := by nlinarith only [h0, h1]
  constructor
  · set y := t + t ^ 3 / 6 with hy
    have hy0 : 0 ≤ y := by positivity
    have ey : y = t * (1 + t ^ 2 / 6) := by rw [hy]; ring
    have hy1 : y ≤ 1 := by
      have : 1 + t ^ 2 / 6 ≤ 2 := by linarith only [hs1]
      rw [ey]; nlinarith only [h0, this, h1]
    have hs := (abs_le.1 (abs_sin_sub_cube_le y)).2
    rw [abs_of_nonneg hy0] at hs
    have p := lo_poly hs0 hs1
    have key : y - y ^ 3 / 6 + y ^ 5 / 120 ≤ t := by
      have e : y - y ^ 3 / 6 + y ^ 5 / 120 =
          t * (1 + t ^ 2 / 6 - t ^ 2 * (1 + t ^ 2 / 6) ^ 3 / 6 +
            (t ^ 2) ^ 2 * (1 + t ^ 2 / 6) ^ 5 / 120) := by rw [ey]; ring
      rw [e]
      calc _ ≤ t * 1 := mul_le_mul_of_nonneg_left p h0.le
        _ = t := mul_one t
    exact (arcsin_cmp hy0 hy1).1 (by linarith only [hs, key])
  · set y := t + t ^ 3 / 6 + t ^ 5 / 10 with hy
    have hy0 : 0 ≤ y := by positivity
    have ey : y = t * (1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) := by rw [hy]; ring
    have hy1 : y ≤ 1 := by
      have : 1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10 ≤ 2 := by nlinarith only [hs1, hs0]
      rw [ey]; nlinarith only [h0, this, h1]
    have hs := (abs_le.1 (abs_sin_sub_cube_le y)).1
    rw [abs_of_nonneg hy0] at hs
    have p := hi_poly hs0 hs1
    have key : t ≤ y - y ^ 3 / 6 - y ^ 5 / 120 := by
      have e : y - y ^ 3 / 6 - y ^ 5 / 120 =
          t * ((1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) -
            t ^ 2 * (1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) ^ 3 / 6 -
            (t ^ 2) ^ 2 * (1 + t ^ 2 / 6 + (t ^ 2) ^ 2 / 10) ^ 5 / 120) := by rw [ey]; ring
      rw [e]
      calc t = t * 1 := (mul_one t).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left p h0.le
    exact (arcsin_cmp hy0 hy1).2 (by linarith only [hs, key])

/-- The Taylor polynomial of `arcsin` of degree 7. -/
noncomputable def arcsinP7 (t : ℝ) : ℝ := t + t ^ 3 / 6 + 3 * t ^ 5 / 40 + 5 * t ^ 7 / 112

/-- The derivatives: `P7' ≤ 1/√(1 - t²) ≤ P7' + 9·t⁸/25`. -/
private theorem deriv_bounds {t : ℝ} (h : t ^ 2 ≤ 1 / 4096) :
    1 + t ^ 2 / 2 + 3 * t ^ 4 / 8 + 5 * t ^ 6 / 16 ≤ 1 / √(1 - t ^ 2) ∧
      1 / √(1 - t ^ 2) ≤ 1 + t ^ 2 / 2 + 3 * t ^ 4 / 8 + 5 * t ^ 6 / 16 + 9 * t ^ 8 / 25 := by
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ 2 := ⟨_, rfl⟩
  have h0 : 0 ≤ s := by rw [hs]; positivity
  rw [show t ^ 4 = s ^ 2 by rw [hs]; ring, show t ^ 6 = s ^ 3 by rw [hs]; ring,
    show t ^ 8 = s ^ 4 by rw [hs]; ring, ← hs]
  rw [← hs] at h
  have hp : 0 < 1 - s := by linarith only [h]
  have hq := sqrt_pos.2 hp
  have h2 := sq_sqrt hp.le
  constructor
  · rw [le_div_iff₀ hq]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, h2]
    have : (1 + s / 2 + 3 * s ^ 2 / 8 + 5 * s ^ 3 / 16) ^ 2 * (1 - s) =
        1 - (35 * s ^ 4 / 64 + 7 * s ^ 5 / 32 + 35 * s ^ 6 / 256 + 25 * s ^ 7 / 256) := by ring
    rw [this]
    have : 0 ≤ 35 * s ^ 4 / 64 + 7 * s ^ 5 / 32 + 35 * s ^ 6 / 256 + 25 * s ^ 7 / 256 := by positivity
    linarith only [this]
  · rw [div_le_iff₀ hq]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, h2]
    have hs4 : 0 ≤ s ^ 4 := by positivity
    have hY : (1 + s / 2 + 3 * s ^ 2 / 8 + 5 * s ^ 3 / 16) ^ 2 * (1 - s) =
        1 - s ^ 4 * (35 / 64 + 7 * s / 32 + 35 * s ^ 2 / 256 + 25 * s ^ 3 / 256) := by ring
    have hB : 35 / 64 + 7 * s / 32 + 35 * s ^ 2 / 256 + 25 * s ^ 3 / 256 ≤ 6 / 10 := by
      have a : s ^ 2 ≤ 1 := pow_le_one₀ h0 (by linarith only [h])
      have b : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one h0 (by linarith only [h]) (by norm_num)
      have c : s ^ 2 ≤ s * (1 / 4096) := by rw [sq]; exact mul_le_mul_of_nonneg_left h h0
      linarith only [h, a, b, c]
    have hC : 6 / 10 ≤ 18 / 25 * (1 - s) := by linarith only [h]
    set Y := 1 + s / 2 + 3 * s ^ 2 / 8 + 5 * s ^ 3 / 16
    have hY1 : 1 ≤ Y := by
      have : 0 ≤ s / 2 + 3 * s ^ 2 / 8 + 5 * s ^ 3 / 16 := by positivity
      calc (1 : ℝ) ≤ 1 + (s / 2 + 3 * s ^ 2 / 8 + 5 * s ^ 3 / 16) := le_add_of_nonneg_right this
        _ = Y := by ring
    have k1 := mul_le_mul_of_nonneg_left (hB.trans hC) hs4
    have k2 : 0 ≤ (Y - 1) * (s ^ 4 * (1 - s)) :=
      mul_nonneg (by linarith only [hY1]) (mul_nonneg hs4 hp.le)
    have k3 : 0 ≤ (9 * s ^ 4 / 25) ^ 2 * (1 - s) := mul_nonneg (sq_nonneg _) hp.le
    have e : (Y + 9 * s ^ 4 / 25) ^ 2 * (1 - s) = Y ^ 2 * (1 - s) + s ^ 4 * (18 / 25 * (1 - s)) +
        18 / 25 * ((Y - 1) * (s ^ 4 * (1 - s))) + (9 * s ^ 4 / 25) ^ 2 * (1 - s) := by ring
    rw [e, hY]
    linarith only [k1, k2, k3]

private theorem hasDeriv_P7 (c t : ℝ) : HasDerivAt (fun t => arcsinP7 t + c * t ^ 9)
    (1 + t ^ 2 / 2 + 3 * t ^ 4 / 8 + 5 * t ^ 6 / 16 + c * (9 * t ^ 8)) t := by
  unfold arcsinP7
  have h := (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 6)).add
    (((hasDerivAt_pow 5 t).const_mul 3).div_const 40)).add
    (((hasDerivAt_pow 7 t).const_mul 5).div_const 112) |>.add ((hasDerivAt_pow 9 t).const_mul c)
  refine h.congr_deriv ?_
  norm_num; ring

/-- **`arcsin` to the seventh order**: within `|t|⁹/25` of its Taylor polynomial for `|t| ≤ 2^-6`. -/
theorem arcsin_taylor7 {t : ℝ} (h : |t| ≤ 1 / 64) : |arcsin t - arcsinP7 t| ≤ |t| ^ 9 / 25 := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 64 → |arcsin t - arcsinP7 t| ≤ t ^ 9 / 25 := fun t h0 h1 => by
    have dom : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 64), x ≠ -1 ∧ x ≠ 1 ∧ x ^ 2 ≤ 1 / 4096 := fun x hx =>
      ⟨by linarith only [hx.1], by linarith only [hx.2], by
        have := pow_le_pow_left₀ hx.1 hx.2 2; norm_num at this ⊢; linarith only [this]⟩
    have mono : ∀ (f f' : ℝ → ℝ), (∀ x ∈ Set.Icc (0 : ℝ) (1 / 64), HasDerivAt f (f' x) x) →
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 64), 0 ≤ f' x) → f 0 ≤ f t := fun f f' hd hn => by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
      rw [(hd x (interior_subset hx)).deriv]; exact hn x (interior_subset hx)
    have m1 := mono (fun x => arcsin x - (arcsinP7 x + 0 * x ^ 9)) _
      (fun x hx => (hasDerivAt_arcsin (dom x hx).1 (dom x hx).2.1).sub (hasDeriv_P7 0 x))
      (fun x hx => by have := (deriv_bounds (dom x hx).2.2).1; linarith only [this])
    have m2 := mono (fun x => arcsinP7 x + 1 / 25 * x ^ 9 - arcsin x) _
      (fun x hx => (hasDeriv_P7 (1 / 25) x).sub (hasDerivAt_arcsin (dom x hx).1 (dom x hx).2.1))
      (fun x hx => by have := (deriv_bounds (dom x hx).2.2).2; linarith only [this])
    simp only [arcsinP7, arcsin_zero] at m1 m2 ⊢
    norm_num at m1 m2
    rw [abs_le]; constructor <;> linarith only [m1, m2, pow_nonneg h0 9]
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢; exact key t h0 h
  · rw [abs_of_nonpos h0] at h ⊢
    have := key (-t) (by linarith only [h0]) h
    rwa [arcsin_neg, show arcsinP7 (-t) = -arcsinP7 t by unfold arcsinP7; ring,
      show -arcsin t - -arcsinP7 t = -(arcsin t - arcsinP7 t) by ring, abs_neg] at this

end Mathri.Real
