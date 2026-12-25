/-
`atanh` of a complex number by its parts,

  `atanh (x + iy) = ¼ log1p (4x / ((1-x)² + y²)) + ½ i atan2 (2y, 1 - x² - y²)`,

and how its parts move when their operands do: `log1p` of a product `q (1 + δ)`, and the angle of a
vector `(N, w)` when `N` moves by `δ` times its length.
-/
module

public import Mathri.Real.Atan2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace Mathri.Complex.Atanh

open Mathri.Real (atan2R)

/-- The principal value of `atanh`, by one logarithm. On the cuts (`y = 0`, `|x| > 1`) its imaginary
part is `π/2`. -/
noncomputable def atanhC (z : ℂ) : ℂ := Complex.log ((1 + z) / (1 - z)) / 2

/-- `atan z = -i atanh (iz)`. -/
theorem arctan_eq (z : ℂ) : Complex.arctan z = -Complex.I * atanhC (Complex.I * z) := by
  unfold Complex.arctan atanhC; rw [mul_comm Complex.I z]; ring

/-- `4|x| / ((1-|x|)² + y²)`. -/
noncomputable def qA (x y : ℝ) : ℝ := 4 * |x| / ((1 - |x|) ^ 2 + y ^ 2)

/-- The real part of `atanh (x + iy)` for `x ≥ 0`, and of its negative for `x ≤ 0`. -/
noncomputable def reA (x y : ℝ) : ℝ := Real.log (1 + qA x y) / 4

/-- The angle of the vector `(N, w)`, `w > 0`. -/
noncomputable def ang (N w : ℝ) : ℝ := Real.pi / 2 - Real.arctan (N / w)

theorem den_pos {x y : ℝ} (h : ¬ (|x| = 1 ∧ y = 0)) : 0 < (1 - |x|) ^ 2 + y ^ 2 := by
  by_contra hc
  have h1 := sq_nonneg (1 - |x|)
  have h2 := sq_nonneg y
  have e1 : (1 - |x|) ^ 2 = 0 := by linarith only [hc, h1, h2]
  have e2 : y ^ 2 = 0 := by linarith only [hc, h1, h2]
  exact h ⟨by linarith only [pow_eq_zero_iff two_ne_zero |>.1 e1],
    pow_eq_zero_iff two_ne_zero |>.1 e2⟩

theorem one_add_qA {x y : ℝ} (h : ¬ (|x| = 1 ∧ y = 0)) :
    1 + qA x y = ((1 + |x|) ^ 2 + y ^ 2) / ((1 - |x|) ^ 2 + y ^ 2) := by
  have hD := den_pos h
  unfold qA; field_simp; ring

theorem qA_nonneg (x y : ℝ) : 0 ≤ qA x y := by unfold qA; positivity

/-- The real part. -/
theorem atanhC_re {x y : ℝ} (h : ¬ (|x| = 1 ∧ y = 0)) :
    (atanhC ⟨x, y⟩).re = (if x < 0 then -1 else 1) * reA x y := by
  have hD := den_pos h
  have hN : 0 < (1 + |x|) ^ 2 + y ^ 2 := by positivity
  have h1 : (atanhC ⟨x, y⟩).re =
      Real.log (((1 + x) ^ 2 + y ^ 2) / ((1 - x) ^ 2 + y ^ 2)) / 4 := by
    unfold atanhC
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.log_re]
    have e : ‖(1 + (⟨x, y⟩ : ℂ)) / (1 - ⟨x, y⟩)‖ ^ 2 =
        ((1 + x) ^ 2 + y ^ 2) / ((1 - x) ^ 2 + y ^ 2) := by
      rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      congr 1 <;> ring
    rw [← e, Real.log_pow]; push_cast; ring
  rw [h1, reA, one_add_qA h]
  rcases lt_or_ge x 0 with hx | hx
  · rw [ite_eq_left hx]
    rw [abs_of_neg hx] at hD hN ⊢
    rw [show ((1 + x) ^ 2 + y ^ 2) / ((1 - x) ^ 2 + y ^ 2) =
      (((1 + -x) ^ 2 + y ^ 2) / ((1 - -x) ^ 2 + y ^ 2))⁻¹ by
        rw [inv_div, sub_neg_eq_add, ← sub_eq_add_neg], Real.log_inv]
    ring
  · rw [ite_eq_right (not_lt.2 hx), abs_of_nonneg hx, one_mul]

/-- The argument of `N + iw`, `w > 0`. -/
theorem arg_eq_ang {N w : ℝ} (hw : 0 < w) : Complex.arg ⟨N, w⟩ = ang N w := by
  set t := N / w with ht
  have hs : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  have e : (⟨N, w⟩ : ℂ) = ((w * Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) *
      (Complex.cos ((ang N w : ℝ) : ℂ) + Complex.sin ((ang N w : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ang, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, ← ht, Real.sin_arctan, Real.cos_arctan]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]
      rw [ht] at hs ⊢; field_simp; simp; ring
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]
      rw [ht] at hs ⊢; field_simp; simp
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  have := Real.pi_pos
  constructor <;> unfold ang <;> linarith only [h1, h2, this]

/-- `(1 + z)/(1 - z)` and `1 - |z|² + 2iy` have one argument. -/
private theorem arg_quot {x y : ℝ} (h : ¬ (|x| = 1 ∧ y = 0)) :
    Complex.arg ((1 + (⟨x, y⟩ : ℂ)) / (1 - ⟨x, y⟩)) =
      Complex.arg ⟨(1 - |x|) * (1 + |x|) - y ^ 2, 2 * y⟩ := by
  have hD : 0 < (1 - x) ^ 2 + y ^ 2 := by
    by_contra hc
    have h1 := sq_nonneg (1 - x)
    have h2 := sq_nonneg y
    have e1 : (1 - x) ^ 2 = 0 := by linarith only [hc, h1, h2]
    have e2 : y ^ 2 = 0 := by linarith only [hc, h1, h2]
    have : x = 1 := by linarith only [pow_eq_zero_iff two_ne_zero |>.1 e1]
    exact h ⟨by rw [this, abs_one], pow_eq_zero_iff two_ne_zero |>.1 e2⟩
  have hx : (1 - |x|) * (1 + |x|) = 1 - x ^ 2 := by rw [← sq_abs x]; ring
  have e : (1 + (⟨x, y⟩ : ℂ)) / (1 - ⟨x, y⟩) =
      (((1 - x) ^ 2 + y ^ 2)⁻¹ : ℝ) * ⟨(1 - |x|) * (1 + |x|) - y ^ 2, 2 * y⟩ := by
    have hns : Complex.normSq (1 - ⟨x, y⟩) = (1 - x) ^ 2 + y ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [hx]
    apply Complex.ext
    · rw [Complex.div_re, hns, Complex.re_ofReal_mul]; simp; field_simp; ring
    · rw [Complex.div_im, hns, Complex.im_ofReal_mul]; simp; field_simp; ring
  rw [e, Complex.arg_real_mul _ (inv_pos.2 hD)]

/-- The imaginary part for `y > 0`. -/
theorem atanhC_im {x y : ℝ} (hy : 0 < y) :
    (atanhC ⟨x, y⟩).im = ang ((1 - |x|) * (1 + |x|) - y ^ 2) (2 * y) / 2 := by
  unfold atanhC
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im,
    arg_quot (fun h => hy.ne' h.2), arg_eq_ang (by linarith only [hy])]

/-- The imaginary part for `y < 0`. -/
theorem atanhC_im_neg {x y : ℝ} (hy : y < 0) :
    (atanhC ⟨x, y⟩).im = -(ang ((1 - |x|) * (1 + |x|) - y ^ 2) (2 * -y) / 2) := by
  have h : ¬ (|x| = 1 ∧ y = 0) := fun h => hy.ne h.2
  unfold atanhC
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im, arg_quot h,
    ← arg_eq_ang (by linarith only [hy])]
  have e : (⟨(1 - |x|) * (1 + |x|) - y ^ 2, 2 * y⟩ : ℂ) =
      (starRingEnd ℂ) ⟨(1 - |x|) * (1 + |x|) - y ^ 2, 2 * -y⟩ := by
    apply Complex.ext <;> simp
  rw [e, Complex.arg_conj, ite_eq_right]
  · ring
  · intro hc
    have := (Complex.arg_eq_pi_iff.1 hc).2
    simp at this; exact hy.ne this

/-- The imaginary part on the real axis between the branch points. -/
theorem atanhC_im_zero {x : ℝ} (hx : |x| < 1) : (atanhC ⟨x, 0⟩).im = 0 := by
  unfold atanhC
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im,
    arg_quot (fun h => hx.ne h.1)]
  have h0 : 0 < (1 - |x|) * (1 + |x|) - 0 ^ 2 := by
    have := mul_pos (sub_pos.2 hx) (by positivity : 0 < 1 + |x|); linarith only [this]
  have e : (⟨(1 - |x|) * (1 + |x|) - 0 ^ 2, 2 * 0⟩ : ℂ) =
      (((1 - |x|) * (1 + |x|) - 0 ^ 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp
  rw [e, Complex.arg_ofReal_of_nonneg h0.le, zero_div]

/-- `atan2` by `ang`. -/
theorem atan2R_eq_ang {N w : ℝ} (hw : 0 < w) (hN : N ≠ 0) : atan2R w N = ang N w := by
  have h := Mathri.Real.atan2R_abs hw.ne' hN
  rw [h, ite_eq_left hw, one_mul, abs_of_pos hw, ang]
  rcases lt_or_gt_of_ne hN with h | h
  · rw [ite_eq_right (not_lt.2 h.le), abs_of_neg h, show N / w = -((w / -N)⁻¹) by rw [inv_div]; ring,
      Real.arctan_neg, Real.arctan_inv_of_pos (div_pos hw (by linarith only [h]))]
    ring
  · rw [ite_eq_left h, abs_of_pos h, show N / w = (w / N)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos hw h)]
    ring

theorem atan2R_eq_neg_ang {N w : ℝ} (hw : w < 0) (hN : N ≠ 0) : atan2R w N = -ang N (-w) := by
  have hw' : 0 < -w := by linarith only [hw]
  rw [Mathri.Real.atan2R_abs hw.ne hN, ite_eq_right (not_lt.2 hw.le), ← atan2R_eq_ang hw' hN,
    Mathri.Real.atan2R_abs hw'.ne' hN, ite_eq_left hw', abs_neg]
  ring

theorem ang_pos (N w : ℝ) : 0 < ang N w := by
  have := Real.arctan_lt_pi_div_two (N / w); unfold ang; linarith only [this]

theorem ang_lt_pi (N w : ℝ) : ang N w < Real.pi := by
  have := Real.neg_pi_div_two_lt_arctan (N / w); unfold ang; linarith only [this]

/-- `log1p` moves by no more than its operand, relatively. -/
theorem log1p_rel {q q' ε : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ ε) (hε : ε < 1) (h : |q' - q| ≤ ε * q) :
    |Real.log (1 + q') - Real.log (1 + q)| ≤ ε / (1 - ε) * Real.log (1 + q) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h1ε : 0 < 1 - ε := by linarith only [hε]
  have hq1 : 0 < 1 + q := by linarith only [hq]
  have hq' : 0 ≤ q' := by nlinarith only [h1, mul_nonneg h1ε.le hq]
  have hq1' : 0 < 1 + q' := by linarith only [hq']
  -- `q / (1 + q) ≤ log (1 + q)`
  have hL : q / (1 + q) ≤ Real.log (1 + q) := by
    have := Real.one_sub_inv_le_log_of_pos hq1
    have e : 1 - (1 + q)⁻¹ = q / (1 + q) := by field_simp; ring
    rwa [e] at this
  have hL0 : 0 ≤ q / (1 + q) := by positivity
  have hk : ε * (q / (1 + q)) ≤ ε / (1 - ε) * Real.log (1 + q) := by
    refine mul_le_mul ?_ hL hL0 (div_nonneg h0 h1ε.le)
    rw [le_div_iff₀ h1ε]; nlinarith only [h0]
  rw [abs_le]; constructor
  · -- `log ((1+q)/(1+q')) ≤ (q - q')/(1 + q')`
    have hd := Real.log_le_sub_one_of_pos (div_pos hq1 hq1')
    rw [Real.log_div hq1.ne' hq1'.ne'] at hd
    have e : (1 + q) / (1 + q') - 1 ≤ ε / (1 - ε) * (q / (1 + q)) := by
      rw [div_sub_one hq1'.ne', div_mul_div_comm, div_le_div_iff₀ hq1' (by positivity)]
      have a1 : 1 + q - (1 + q') ≤ ε * q := by linarith only [h1]
      have a2 : (1 - ε) * (1 + q) ≤ 1 + q' := by nlinarith only [h1, h0]
      calc (1 + q - (1 + q')) * ((1 - ε) * (1 + q))
          ≤ ε * q * ((1 - ε) * (1 + q)) :=
            mul_le_mul_of_nonneg_right a1 (by positivity)
        _ ≤ ε * q * (1 + q') := mul_le_mul_of_nonneg_left a2 (by positivity)
    have := mul_le_mul_of_nonneg_left hL (div_nonneg h0 h1ε.le)
    linarith only [hd, e, this]
  · have hd := Real.log_le_sub_one_of_pos (div_pos hq1' hq1)
    rw [Real.log_div hq1'.ne' hq1.ne'] at hd
    have e : (1 + q') / (1 + q) - 1 ≤ ε * (q / (1 + q)) := by
      rw [div_sub_one hq1.ne', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [h2]) hq1.le
    linarith only [hd, e, hk]

/-- The length of `(a - y², 2y)`, `a = 1 - x²`, is at least `|a| + y²`. -/
theorem len_ge {a y : ℝ} (ha : a ≤ 1) : (|a| + y ^ 2) ^ 2 ≤ (a - y ^ 2) ^ 2 + (2 * y) ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg (sub_nonneg.2 ha) (sq_nonneg y)]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg y]

/-- **The angle is stable**: when `N` moves by `ε` times a length at most that of the vector
`(N, w)`, its angle moves by at most `ε / (1-ε)²`, relatively. -/
theorem ang_rel {N N' w M ε : ℝ} (hw : 0 < w) (h0 : 0 ≤ ε) (hε : ε < 1)
    (hMN : M ^ 2 ≤ N ^ 2 + w ^ 2) (h : |N' - N| ≤ ε * M) :
    |ang N' w - ang N w| ≤ ε / (1 - ε) ^ 2 * ang N w := by
  set a := N / w with ha
  set b := N' / w with hb
  set r := Real.sqrt (1 + a ^ 2) with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith only [sq_nonneg a])
  have hr2 : r ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have h1ε : 0 < 1 - ε := by linarith only [hε]
  have har : |a| ≤ r := Real.abs_le_sqrt (by linarith only [])
  have hMr : M ≤ w * r := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hr2, ha]; field_simp; linarith only [hMN]
  have hab : |b - a| ≤ ε * r := by
    rw [hb, ha, ← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    refine h.trans ?_
    calc ε * M ≤ ε * (w * r) := mul_le_mul_of_nonneg_left hMr h0
      _ = ε * r * w := by ring
  -- the derivative of `arctan` between `a` and `b`
  have hder : ∀ t ∈ Set.uIcc a b, ‖1 / (1 + t ^ 2)‖ ≤ 1 / ((1 - ε) * r) ^ 2 := by
    intro t ht
    have hta : |t - a| ≤ ε * r := (Set.abs_sub_left_of_mem_uIcc ht).trans hab
    rw [Real.norm_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 := abs_sub_abs_le_abs_sub a t
    rw [abs_sub_comm] at h1
    have h2 : |a| - ε * r ≤ |t| := by linarith only [h1, hta]
    have hεr : 0 ≤ ε * r := by positivity
    have e : ((1 - ε) * r) ^ 2 = r ^ 2 - 2 * (ε * r) * r + (ε * r) ^ 2 := by ring
    rw [e, hr2]
    rcases le_total (ε * r) |a| with hc | hc
    · have h3 : (|a| - ε * r) ^ 2 ≤ |t| ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hc]) h2 2
      rw [sq_abs] at h3
      have h4 : (|a| - ε * r) ^ 2 = a ^ 2 - 2 * (ε * r) * |a| + (ε * r) ^ 2 := by
        rw [← sq_abs a]; ring
      have h5 := mul_le_mul_of_nonneg_left har (by positivity : 0 ≤ 2 * (ε * r))
      linarith only [h3, h4, h5]
    · have h3 : |a| * |a| ≤ ε * r * r := mul_le_mul hc har (abs_nonneg a) hεr
      rw [abs_mul_abs_self] at h3
      have h4 : (ε * r) ^ 2 ≤ ε * r * r := by
        have : ε * r ≤ r := by nlinarith only [hε, hr1]
        rw [sq]; exact mul_le_mul_of_nonneg_left this hεr
      linarith only [h3, h4, sq_nonneg t]
  have hmv := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan) (f' := fun t => 1 / (1 + t ^ 2))
    (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt) hder
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  -- the angle is at least its sine, `1 / r`
  have hsin : 1 / r ≤ ang N w := by
    have h1 := Real.sin_le (ang_pos N w).le
    have h2 : Real.sin (ang N w) = 1 / r := by
      unfold ang; rw [Real.sin_pi_div_two_sub, Real.cos_arctan]
    rwa [h2] at h1
  have e1 : ang N' w - ang N w = -(Real.arctan b - Real.arctan a) := by unfold ang; ring
  rw [e1, abs_neg]
  refine hmv.trans ?_
  calc 1 / ((1 - ε) * r) ^ 2 * |b - a| ≤ 1 / ((1 - ε) * r) ^ 2 * (ε * r) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
    _ = ε / (1 - ε) ^ 2 * (1 / r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsin (by positivity)

end Mathri.Complex.Atanh
