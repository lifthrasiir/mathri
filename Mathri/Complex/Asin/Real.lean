/-
The inverse sine and cosine and their hyperbolic counterparts on complex numbers, as ISO C defines
them (principal values, with Kahan's cuts), and Kahan's formulas for their parts, which have no
cancellation: with `√(1-z) = a + ib` and `√(1+z) = c + id`, whose imaginary parts have opposite
signs,

* `arcsin z = atan2(x, ac - bd) + i arsinh(ad - bc)`,
* `arccos z = 2 atan2(a, c) - i arsinh(ad - bc)`,
* `arcosh z = arsinh|ad - bc| ± i 2 atan2(a, c)`, with the sign of the imaginary part of `z`.
-/
module

public import Mathri.Complex.Sqrt.Real
public import Mathri.Real.Atan2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace Mathri.Complex

open Mathri.Real (atan2R)

/-- `arcsin z = -i log(iz + √(1-z) √(1+z))`: the principal value, with cuts on the real axis
outside `[-1, 1]`. -/
noncomputable def casinC (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + csqrtC (1 - z) * csqrtC (1 + z))

/-- `arccos z = π/2 - arcsin z`. -/
noncomputable def cacosC (z : ℂ) : ℂ := (Real.pi / 2 : ℝ) - casinC z

/-- `arsinh z = log(z + √(1-iz) √(1+iz))`: the principal value, with cuts on the imaginary axis
outside `[-i, i]`. -/
noncomputable def casinhC (z : ℂ) : ℂ :=
  Complex.log (z + csqrtC (1 - Complex.I * z) * csqrtC (1 + Complex.I * z))

/-- `arcosh z = log(z + √(z-1) √(z+1))`: the principal value, with its cut on the real axis below
`1`. -/
noncomputable def cacoshC (z : ℂ) : ℂ := Complex.log (z + csqrtC (z - 1) * csqrtC (z + 1))

/-- The cosine and sine of `atan2(y, x)` for `x ≥ 0`, and its range. -/
theorem atan2R_cos_sin {y x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (h : x ^ 2 + y ^ 2 = m ^ 2) :
    Real.cos (atan2R y x) = x / m ∧ Real.sin (atan2R y x) = y / m ∧
      -(Real.pi / 2) ≤ atan2R y x ∧ atan2R y x ≤ Real.pi / 2 ∧ (0 ≤ y → 0 ≤ atan2R y x) ∧
      (y ≤ 0 → atan2R y x ≤ 0) := by
  have hpi := Real.pi_pos
  unfold atan2R
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp only [lt_irrefl, ite_false]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hn : ¬ 0 < y := not_lt.2 hy.le
      have hym : y = -m := by nlinarith only [h, hy, hm]
      simp only [hn, hy, ite_true, ite_false, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two, zero_div]
      refine ⟨trivial, ?_, le_rfl, by linarith only [hpi], fun h => absurd h (not_le.2 hy),
        fun _ => by linarith only [hpi]⟩
      rw [hym]; field_simp
    · exfalso; have : 0 < m ^ 2 := by positivity
      linarith only [h, this]
    · have hym : y = m := by nlinarith only [h, hy, hm]
      simp only [hy, ite_true, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div]
      refine ⟨trivial, ?_, by linarith only [hpi], le_rfl, fun _ => by linarith only [hpi],
        fun h => absurd h (not_le.2 hy)⟩
      rw [hym]; field_simp
  · simp only [hx', ite_true]
    have hs : √(1 + (y / x) ^ 2) = m / x := by
      rw [show 1 + (y / x) ^ 2 = (m / x) ^ 2 by
        rw [div_pow, div_pow, ← h]; field_simp]
      exact Real.sqrt_sq (by positivity)
    refine ⟨?_, ?_, (Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le,
      fun hy => Real.arctan_nonneg.2 (div_nonneg hy hx), fun hy => ?_⟩
    · rw [Real.cos_arctan, hs, one_div_div]
    · rw [Real.sin_arctan, hs]; field_simp
    · rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg hy hx)

/-- The logarithm of a number given by its modulus and argument. -/
private theorem log_of {w : ℂ} {V θ : ℝ} (hr : w.re = Real.exp V * Real.cos θ)
    (hi : w.im = Real.exp V * Real.sin θ) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    Complex.log w = ⟨V, θ⟩ := by
  have : w = Complex.exp ⟨V, θ⟩ := by
    apply Complex.ext
    · rw [Complex.exp_re, hr]
    · rw [Complex.exp_im, hi]
  rw [this, Complex.log_exp h1 h2]

/-- What the two square roots satisfy. -/
private structure Roots (x y a b c d : ℝ) : Prop where
  a0 : 0 ≤ a
  c0 : 0 ≤ c
  e1 : a ^ 2 - b ^ 2 + (c ^ 2 - d ^ 2) = 2
  e2 : a * b + c * d = 0
  ex : c ^ 2 - d ^ 2 - (a ^ 2 - b ^ 2) = 2 * x
  ey : c * d - a * b = y

private theorem roots (x y : ℝ) :
    Roots x y (csqrtC (1 - ⟨x, y⟩)).re (csqrtC (1 - ⟨x, y⟩)).im
      (csqrtC (1 + ⟨x, y⟩)).re (csqrtC (1 + ⟨x, y⟩)).im := by
  have ep : (1 - ⟨x, y⟩ : ℂ) = ⟨1 - x, -y⟩ := by apply Complex.ext <;> simp
  have eq : (1 + ⟨x, y⟩ : ℂ) = ⟨1 + x, y⟩ := by apply Complex.ext <;> simp
  have hp := csqrtC_sq (1 - ⟨x, y⟩)
  have hq := csqrtC_sq (1 + ⟨x, y⟩)
  have p1 := congrArg Complex.re hp
  have p2 := congrArg Complex.im hp
  have q1 := congrArg Complex.re hq
  have q2 := congrArg Complex.im hq
  rw [Complex.mul_re] at p1 q1
  rw [Complex.mul_im] at p2 q2
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im] at p1 p2 q1 q2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ep, csqrtC_re]; exact sqRe_nonneg _ _
  · rw [eq, csqrtC_re]; exact sqRe_nonneg _ _
  · linear_combination p1 + q1
  · linear_combination (p2 + q2) / 2
  · linear_combination q1 - p1
  · linear_combination (q2 - p2) / 2

section
variable {x y a b c d : ℝ}

/-- `M = (a² + b² + c² + d²)/2`, the `cosh` of the imaginary part. -/
private theorem Roots.M (h : Roots x y a b c d) :
    let M := (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2
    0 < M ∧ 1 + (a * d - b * c) ^ 2 = M ^ 2 ∧ (a * c - b * d) ^ 2 + x ^ 2 = M ^ 2 ∧
      √(1 + (a * d - b * c) ^ 2) = M := by
  obtain ⟨-, -, e1, e2, ex, -⟩ := h
  have hM : 0 < (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 := by
    nlinarith only [e1, sq_nonneg b, sq_nonneg d]
  have h1 : 1 + (a * d - b * c) ^ 2 = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2) ^ 2 := by
    linear_combination (-(a * b + c * d)) * e2 - ((a ^ 2 - b ^ 2 + (c ^ 2 - d ^ 2)) / 4 + 1 / 2) * e1
  have hx : x = (c ^ 2 - d ^ 2 - (a ^ 2 - b ^ 2)) / 2 := by linear_combination -ex / 2
  refine ⟨hM, h1, ?_, ?_⟩
  · rw [← h1, hx]
    linear_combination ((a ^ 2 - b ^ 2 + (c ^ 2 - d ^ 2)) / 4 + 1 / 2) * e1
  · rw [h1]; exact Real.sqrt_sq hM.le

/-- The signs: `bd ≤ 0`, `ad` and `-bc` have one sign, that of `y`. -/
private theorem Roots.signs (h : Roots x y a b c d) :
    b * d ≤ 0 ∧ |a * d - b * c| = a * |d| + |b| * c ∧ a * c - b * d = a * c + |b| * |d| ∧
      (0 < y → 0 < a * d - b * c) ∧ (y < 0 → a * d - b * c < 0) := by
  obtain ⟨a0, c0, e1, e2, -, ey⟩ := h
  have key : b * d ≤ 0 ∧ 0 ≤ (a * d) * (-(b * c)) := by
    have e : (a * d) * (-(b * c)) = (a * c) * (-(b * d)) := by ring
    have hbd : b * d ≤ 0 := by
      rcases eq_or_lt_of_le a0 with rfl | ha
      · have hcd : c * d = 0 := by linarith only [e2]
        rcases mul_eq_zero.1 hcd with rfl | rfl
        · exfalso; nlinarith only [e1, sq_nonneg b, sq_nonneg d]
        · simp
      · have : a * (b * d) = -(c * d ^ 2) := by linear_combination d * e2
        have h2 : 0 ≤ c * d ^ 2 := by positivity
        by_contra hc
        have := mul_pos ha (not_le.1 hc)
        linarith
    refine ⟨hbd, ?_⟩
    rw [e]; exact mul_nonneg (mul_nonneg a0 c0) (by linarith only [hbd])
  refine ⟨key.1, ?_, ?_, ?_, ?_⟩
  · have h1 : a * |d| = |a * d| := by rw [abs_mul, abs_of_nonneg a0]
    have h2 : |b| * c = |-(b * c)| := by rw [abs_neg, abs_mul, abs_of_nonneg c0]
    rw [h1, h2, sub_eq_add_neg]
    rcases mul_nonneg_iff.1 key.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [abs_of_nonneg h3, abs_of_nonneg h4, abs_of_nonneg (add_nonneg h3 h4)]
    · rw [abs_of_nonpos h3, abs_of_nonpos h4, abs_of_nonpos (add_nonpos h3 h4)]; ring
  · rw [← abs_mul, abs_of_nonpos key.1]; ring
  · intro hy
    have h1 : 0 < c * d := by linarith only [e2, ey, hy]
    have h2 : a * b < 0 := by linarith only [e2, ey, hy]
    have hd := pos_of_mul_pos_right h1 c0
    have hc := pos_of_mul_pos_left h1 hd.le
    have ha : 0 < a := lt_of_le_of_ne a0 (fun h => by rw [← h] at h2; simp at h2)
    have hb : b < 0 := by by_contra hb; exact absurd (mul_nonneg a0 (not_lt.1 hb)) (not_le.2 h2)
    have := mul_pos ha hd
    have := mul_neg_of_neg_of_pos hb hc
    linarith
  · intro hy
    have h1 : c * d < 0 := by linarith only [e2, ey, hy]
    have h2 : 0 < a * b := by linarith only [e2, ey, hy]
    have hb := pos_of_mul_pos_right h2 a0
    have ha := pos_of_mul_pos_left h2 hb.le
    have hc : 0 < c := lt_of_le_of_ne c0 (fun h => by rw [← h] at h1; simp at h1)
    have hd : d < 0 := by by_contra hd; exact absurd (mul_nonneg c0 (not_lt.1 hd)) (not_le.2 h1)
    have := mul_pos hb hc
    have := mul_neg_of_pos_of_neg ha hd
    linarith

/-- `atan2(a, c)`, doubled. -/
private theorem Roots.half (h : Roots x y a b c d) :
    Real.cos (2 * atan2R a c) = x / ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2) ∧
    0 ≤ atan2R a c ∧ atan2R a c ≤ Real.pi / 2 := by
  have hM := h.M.1
  obtain ⟨a0, c0, e1, e2, ex, -⟩ := h
  have hac : 0 < c ^ 2 + a ^ 2 := by nlinarith only [e1, sq_nonneg b, sq_nonneg d]
  obtain ⟨h1, -, -, h4, h5, -⟩ := atan2R_cos_sin (y := a) c0 (Real.sqrt_pos.2 hac)
    (Real.sq_sqrt hac.le).symm
  refine ⟨?_, h5 a0, h4⟩
  rw [Real.cos_two_mul, h1, div_pow, Real.sq_sqrt hac.le]
  have hx : x = (c ^ 2 - d ^ 2 - (a ^ 2 - b ^ 2)) / 2 := by linear_combination -ex / 2
  rw [eq_div_iff hM.ne', hx]
  apply mul_right_cancel₀ hac.ne'
  have e := div_mul_cancel₀ (c ^ 2) hac.ne'
  linear_combination (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * e - (a * b - c * d) * e2

end

/-- **Kahan's formulas** for the arcsine. -/
private theorem casinC_eq (x y : ℝ) {a b c d : ℝ} (hp : csqrtC (1 - ⟨x, y⟩) = ⟨a, b⟩)
    (hq : csqrtC (1 + ⟨x, y⟩) = ⟨c, d⟩) (h : Roots x y a b c d) :
    casinC ⟨x, y⟩ = ⟨atan2R x (a * c - b * d), Real.arsinh (a * d - b * c)⟩ := by
  obtain ⟨hM, hM1, hM2, hM3⟩ := h.M
  obtain ⟨hbd, -, -, -, -⟩ := h.signs
  obtain ⟨a0, c0, e1, e2, ex, ey⟩ := h
  have hN : 0 ≤ a * c - b * d := by have := mul_nonneg a0 c0; linarith only [this, hbd]
  obtain ⟨hc, hs, h1, h2, -, -⟩ := atan2R_cos_sin hN hM hM2
  have hpi := Real.pi_pos
  have he : Real.exp (-Real.arsinh (a * d - b * c)) =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 - (a * d - b * c) := by
    rw [← Real.arsinh_neg, Real.exp_arsinh, neg_sq, hM3]; ring
  have hx : x = (c ^ 2 - d ^ 2 - (a ^ 2 - b ^ 2)) / 2 := by linear_combination -ex / 2
  have hlog : Complex.log (Complex.I * ⟨x, y⟩ + csqrtC (1 - ⟨x, y⟩) * csqrtC (1 + ⟨x, y⟩)) =
      ⟨-Real.arsinh (a * d - b * c), atan2R x (a * c - b * d)⟩ := by
    refine log_of ?_ ?_ (by linarith only [h1, hpi]) (by linarith only [h2, hpi])
    · rw [hp, hq, he, hc]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [mul_div_assoc', eq_div_iff hM.ne', ← ey]
      linear_combination ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2) * e2
    · rw [hp, hq, he, hs]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      rw [mul_div_assoc', eq_div_iff hM.ne', hx]
      linear_combination (a * c + b * d) * e2
  unfold casinC
  rw [hlog]
  apply Complex.ext <;> simp

/-- `|Im arcsin z|` before the `arsinh`: `|ad| + |bc|`. -/
noncomputable def asS (x y : ℝ) : ℝ :=
  sqRe (1 - x) y * sqIm (1 + x) y + sqIm (1 - x) y * sqRe (1 + x) y

/-- The second argument of the `atan2` of `Re arcsin z`: `|ac| + |bd|`. -/
noncomputable def asN (x y : ℝ) : ℝ :=
  sqRe (1 - x) y * sqRe (1 + x) y + sqIm (1 - x) y * sqIm (1 + x) y

theorem asS_nonneg (x y : ℝ) : 0 ≤ asS x y :=
  add_nonneg (mul_nonneg (sqRe_nonneg _ _) (sqIm_nonneg _ _))
    (mul_nonneg (sqIm_nonneg _ _) (sqRe_nonneg _ _))

theorem asN_nonneg (x y : ℝ) : 0 ≤ asN x y :=
  add_nonneg (mul_nonneg (sqRe_nonneg _ _) (sqRe_nonneg _ _))
    (mul_nonneg (sqIm_nonneg _ _) (sqIm_nonneg _ _))

private theorem parts (x y : ℝ) :
    (csqrtC (1 - ⟨x, y⟩)).re = sqRe (1 - x) y ∧ |(csqrtC (1 - ⟨x, y⟩)).im| = sqIm (1 - x) y ∧
    (csqrtC (1 + ⟨x, y⟩)).re = sqRe (1 + x) y ∧ |(csqrtC (1 + ⟨x, y⟩)).im| = sqIm (1 + x) y := by
  have ep : (1 - ⟨x, y⟩ : ℂ) = ⟨1 - x, -y⟩ := by apply Complex.ext <;> simp
  have eq : (1 + ⟨x, y⟩ : ℂ) = ⟨1 + x, y⟩ := by apply Complex.ext <;> simp
  rw [ep, eq, csqrtC_re, csqrtC_re, csqrtC_abs_im, csqrtC_abs_im]
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [← sqRe_abs, abs_neg, sqRe_abs]
  · rw [← sqIm_abs, abs_neg, sqIm_abs]

/-- **The parts of `arcsin z`**: the real part, the magnitude of the imaginary part, and its
sign, that of `y`. -/
theorem casinC_parts (x y : ℝ) :
    (casinC ⟨x, y⟩).re = atan2R x (asN x y) ∧ |(casinC ⟨x, y⟩).im| = Real.arsinh (asS x y) ∧
      (0 < y → 0 < (casinC ⟨x, y⟩).im) ∧ (y < 0 → (casinC ⟨x, y⟩).im < 0) := by
  obtain ⟨a, b, hp⟩ : ∃ a b, csqrtC (1 - ⟨x, y⟩) = ⟨a, b⟩ := ⟨_, _, rfl⟩
  obtain ⟨c, d, hq⟩ : ∃ c d, csqrtC (1 + ⟨x, y⟩) = ⟨c, d⟩ := ⟨_, _, rfl⟩
  have hr := roots x y
  obtain ⟨p1, p2, q1, q2⟩ := parts x y
  simp only [hp, hq] at hr p1 p2 q1 q2
  obtain ⟨-, h1, h2, h3, h4⟩ := hr.signs
  rw [casinC_eq x y hp hq hr]
  have e : asS x y = |a * d - b * c| := by unfold asS; rw [h1, ← p1, ← p2, ← q1, ← q2]
  have e' : asN x y = a * c - b * d := by unfold asN; rw [h2, ← p1, ← p2, ← q1, ← q2]
  rw [e, e']
  refine ⟨rfl, ?_, fun h => Real.arsinh_pos_iff.2 (h3 h), fun h => Real.arsinh_neg_iff.2 (h4 h)⟩
  change |Real.arsinh (a * d - b * c)| = _
  rcases le_total 0 (a * d - b * c) with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arsinh_nonneg_iff.2 h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.arsinh_nonpos_iff.2 h), Real.arsinh_neg]

/-- **The parts of `arccos z`.** -/
theorem cacosC_parts (x y : ℝ) :
    (cacosC ⟨x, y⟩).re = 2 * atan2R (sqRe (1 - x) y) (sqRe (1 + x) y) ∧
      (cacosC ⟨x, y⟩).im = -(casinC ⟨x, y⟩).im := by
  obtain ⟨a, b, hp⟩ : ∃ a b, csqrtC (1 - ⟨x, y⟩) = ⟨a, b⟩ := ⟨_, _, rfl⟩
  obtain ⟨c, d, hq⟩ : ∃ c d, csqrtC (1 + ⟨x, y⟩) = ⟨c, d⟩ := ⟨_, _, rfl⟩
  have hr := roots x y
  obtain ⟨p1, -, q1, -⟩ := parts x y
  simp only [hp, hq] at hr p1 q1
  obtain ⟨hM, -, hM2, -⟩ := hr.M
  obtain ⟨hbd, -, -, -, -⟩ := hr.signs
  have hN := mul_nonneg hr.a0 hr.c0
  obtain ⟨-, hs, h1, h2, -, -⟩ := atan2R_cos_sin (y := x) (by linarith only [hN, hbd]) hM hM2
  obtain ⟨hc, h3, h4⟩ := hr.half
  constructor
  · unfold cacosC
    rw [Complex.sub_re, Complex.ofReal_re, casinC_eq x y hp hq hr, ← p1, ← q1]
    change Real.pi / 2 - atan2R x (a * c - b * d) = _
    have h5 : Real.sin (atan2R x (a * c - b * d)) = Real.sin (Real.pi / 2 - 2 * atan2R a c) := by
      rw [Real.sin_pi_div_two_sub, hc]; exact hs
    have h6 := Real.injOn_sin ⟨h1, h2⟩ ⟨by linarith only [h4], by linarith only [h3]⟩ h5
    linarith only [h6]
  · unfold cacosC
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub]

/-- `arsinh (x + iy)` is `arcsin (y + ix)` with its parts exchanged. -/
theorem casinhC_parts (x y : ℝ) :
    (casinhC ⟨x, y⟩).re = -(casinC ⟨y, -x⟩).im ∧ (casinhC ⟨x, y⟩).im = (casinC ⟨y, -x⟩).re := by
  have e1 : Complex.I * (⟨y, -x⟩ : ℂ) = ⟨x, y⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨y, -x⟩ : ℂ) = -(Complex.I * ⟨x, y⟩) := by apply Complex.ext <;> simp
  unfold casinhC casinC
  rw [e1, e2, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm (csqrtC (1 + _))]
  constructor <;> simp

/-- The real part of `arcsin` does not depend on the sign of `y`, nor the magnitude of the
imaginary part. -/
theorem asS_neg (x y : ℝ) : asS x (-y) = asS x y := by
  unfold asS
  rw [← sqRe_abs _ (-y), ← sqRe_abs _ (-y), ← sqIm_abs _ (-y), ← sqIm_abs _ (-y), abs_neg]
  simp only [sqRe_abs, sqIm_abs]

theorem asN_neg (x y : ℝ) : asN x (-y) = asN x y := by
  unfold asN
  rw [← sqRe_abs _ (-y), ← sqRe_abs _ (-y), ← sqIm_abs _ (-y), ← sqIm_abs _ (-y), abs_neg]
  simp only [sqRe_abs, sqIm_abs]

/-- `log(z + (e + if)(c + id))` for `e + if = √(z-1)`, `c + id = √(z+1)`. -/
private theorem acosh_key {x y e f c d : ℝ} (c0 : 0 ≤ c)
    (h1 : c ^ 2 - d ^ 2 - (e ^ 2 - f ^ 2) = 2) (h2 : c * d - e * f = 0)
    (h3 : c ^ 2 - d ^ 2 + (e ^ 2 - f ^ 2) = 2 * x) (h4 : c * d + e * f = y)
    (f1 : 0 ≤ y → 0 ≤ f) (f2 : y < 0 → f ≤ 0) :
    Complex.log ⟨x + (e * c - f * d), y + (e * d + f * c)⟩ =
      ⟨Real.arsinh (e * c + f * d), 2 * atan2R f c⟩ ∧
    |2 * atan2R f c| = 2 * atan2R |f| c ∧ (0 ≤ y → 0 ≤ 2 * atan2R f c) ∧
      (y < 0 → 2 * atan2R f c ≤ 0) := by
  have hpi := Real.pi_pos
  have hcf : 0 < c ^ 2 + f ^ 2 := by nlinarith only [h1, sq_nonneg d, sq_nonneg e]
  obtain ⟨hc, hs, r1, r2, s1, s2⟩ := atan2R_cos_sin (y := f) c0 (Real.sqrt_pos.2 hcf)
    (Real.sq_sqrt hcf.le).symm
  have hsq := Real.sq_sqrt hcf.le
  have hr0 := Real.sqrt_pos.2 hcf
  have hcp : y < 0 → 0 < c := fun hy => by
    refine lt_of_le_of_ne c0 fun h => ?_
    rw [← h] at h2 h4; linarith only [h2, h4, hy]
  have hC : Real.cos (2 * atan2R f c) = (c ^ 2 - f ^ 2) / (c ^ 2 + f ^ 2) := by
    rw [Real.cos_two_mul, hc, div_pow, hsq]; field_simp; ring
  have hS : Real.sin (2 * atan2R f c) = 2 * c * f / (c ^ 2 + f ^ 2) := by
    rw [Real.sin_two_mul, hc, hs]
    rw [show 2 * (f / √(c ^ 2 + f ^ 2)) * (c / √(c ^ 2 + f ^ 2)) =
      2 * c * f / √(c ^ 2 + f ^ 2) ^ 2 by field_simp, hsq]
  have hM : 0 ≤ (e ^ 2 + f ^ 2 + c ^ 2 + d ^ 2) / 2 := by positivity
  have hE : Real.exp (Real.arsinh (e * c + f * d)) =
      e * c + f * d + (e ^ 2 + f ^ 2 + c ^ 2 + d ^ 2) / 2 := by
    rw [Real.exp_arsinh, show 1 + (e * c + f * d) ^ 2 =
      ((e ^ 2 + f ^ 2 + c ^ 2 + d ^ 2) / 2) ^ 2 by
        linear_combination (-((c ^ 2 - d ^ 2 - (e ^ 2 - f ^ 2)) / 4 + 1 / 2)) * h1 -
          (c * d - e * f) * h2, Real.sqrt_sq hM]
  have hx : x = (c ^ 2 - d ^ 2 + (e ^ 2 - f ^ 2)) / 2 := by linear_combination -h3 / 2
  refine ⟨log_of ?_ ?_ ?_ (by linarith only [r2]), ?_, fun h => ?_, fun h => ?_⟩
  · dsimp only
    rw [hE, hC, mul_div_assoc', eq_div_iff hcf.ne', hx]
    linear_combination (-(c * d + 2 * c * f + e * f)) * h2
  · dsimp only
    rw [hE, hS, mul_div_assoc', eq_div_iff hcf.ne', ← h4]
    linear_combination (c ^ 2 + c * e - d * f - f ^ 2) * h2
  · rcases le_or_gt 0 y with h | h
    · linarith only [s1 (f1 h), hpi]
    · refine lt_of_le_of_ne (by linarith only [r1]) fun h' => ?_
      have : atan2R f c = -(Real.pi / 2) := by linarith only [h']
      rw [this, Real.cos_neg, Real.cos_pi_div_two] at hc
      exact absurd hc (div_pos (hcp h) hr0).ne
  · rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg (f1 h), abs_of_nonneg (by linarith only [s1 (f1 h)])]
    · rw [abs_of_nonpos (f2 h), abs_of_nonpos (by linarith only [s2 (f2 h)])]
      have hc' := hcp h
      unfold atan2R
      simp only [hc', ite_true, neg_div, Real.arctan_neg]; ring
  · linarith only [s1 (f1 h)]
  · linarith only [s2 (f2 h)]

/-- **The parts of `arcosh z`**: the real part, the magnitude of the imaginary part, and its
sign, that of `y`. -/
theorem cacoshC_parts (x y : ℝ) :
    (cacoshC ⟨x, y⟩).re = Real.arsinh (asS x y) ∧
      |(cacoshC ⟨x, y⟩).im| = 2 * atan2R (sqRe (1 - x) y) (sqRe (1 + x) y) ∧
      (0 < y → 0 ≤ (cacoshC ⟨x, y⟩).im) ∧ (y < 0 → (cacoshC ⟨x, y⟩).im ≤ 0) := by
  have ep : (⟨x, y⟩ - 1 : ℂ) = ⟨-(1 - x), y⟩ := by apply Complex.ext <;> simp
  have eq : (⟨x, y⟩ + 1 : ℂ) = ⟨1 + x, y⟩ := by apply Complex.ext <;> simp [add_comm]
  have hp := csqrtC_sq (⟨x, y⟩ - 1)
  have hq := csqrtC_sq (⟨x, y⟩ + 1)
  have p1 := congrArg Complex.re hp
  have p2 := congrArg Complex.im hp
  have q1 := congrArg Complex.re hq
  have q2 := congrArg Complex.im hq
  rw [Complex.mul_re] at p1 q1
  rw [Complex.mul_im] at p2 q2
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im] at p1 p2 q1 q2
  have he : (csqrtC (⟨x, y⟩ - 1)).re = sqIm (1 - x) y := by rw [ep, csqrtC_re, sqRe_neg]
  have hf : |(csqrtC (⟨x, y⟩ - 1)).im| = sqRe (1 - x) y := by rw [ep, csqrtC_abs_im, sqIm_neg]
  have hc : (csqrtC (⟨x, y⟩ + 1)).re = sqRe (1 + x) y := by rw [eq, csqrtC_re]
  have hd : |(csqrtC (⟨x, y⟩ + 1)).im| = sqIm (1 + x) y := by rw [eq, csqrtC_abs_im]
  have f1 : 0 ≤ y → 0 ≤ (csqrtC (⟨x, y⟩ - 1)).im := by rw [ep]; exact csqrtC_im_nonneg
  have f2 : y < 0 → (csqrtC (⟨x, y⟩ - 1)).im ≤ 0 := by rw [ep]; exact csqrtC_im_nonpos
  have d1 : 0 ≤ y → 0 ≤ (csqrtC (⟨x, y⟩ + 1)).im := by rw [eq]; exact csqrtC_im_nonneg
  have d2 : y < 0 → (csqrtC (⟨x, y⟩ + 1)).im ≤ 0 := by rw [eq]; exact csqrtC_im_nonpos
  have c0 : 0 ≤ (csqrtC (⟨x, y⟩ + 1)).re := hc ▸ sqRe_nonneg _ _
  have key := acosh_key (x := x) (y := y) (e := (csqrtC (⟨x, y⟩ - 1)).re)
    (f := (csqrtC (⟨x, y⟩ - 1)).im) (d := (csqrtC (⟨x, y⟩ + 1)).im) c0 (by linear_combination q1 - p1)
    (by linear_combination (q2 - p2) / 2) (by linear_combination q1 + p1)
    (by linear_combination (q2 + p2) / 2) f1 f2
  have hS : (csqrtC (⟨x, y⟩ - 1)).re * (csqrtC (⟨x, y⟩ + 1)).re +
      (csqrtC (⟨x, y⟩ - 1)).im * (csqrtC (⟨x, y⟩ + 1)).im = asS x y := by
    have hfd : 0 ≤ (csqrtC (⟨x, y⟩ - 1)).im * (csqrtC (⟨x, y⟩ + 1)).im := by
      rcases le_or_gt 0 y with h | h
      · exact mul_nonneg (f1 h) (d1 h)
      · exact mul_nonneg_of_nonpos_of_nonpos (f2 h) (d2 h)
    unfold asS
    rw [← he, ← hc, ← hf, ← hd, ← abs_mul, abs_of_nonneg hfd]
    ring
  have hw : cacoshC ⟨x, y⟩ = Complex.log ⟨x + ((csqrtC (⟨x, y⟩ - 1)).re * (csqrtC (⟨x, y⟩ + 1)).re -
      (csqrtC (⟨x, y⟩ - 1)).im * (csqrtC (⟨x, y⟩ + 1)).im),
      y + ((csqrtC (⟨x, y⟩ - 1)).re * (csqrtC (⟨x, y⟩ + 1)).im +
      (csqrtC (⟨x, y⟩ - 1)).im * (csqrtC (⟨x, y⟩ + 1)).re)⟩ := by
    unfold cacoshC
    congr 1
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  rw [hw, key.1, hS]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [← hf, ← hc]; exact key.2.1
  · exact fun h => key.2.2.1 h.le
  · exact key.2.2.2

end Mathri.Complex
