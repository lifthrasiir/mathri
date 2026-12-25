/-
The real branches of Lambert's `W`, the inverses of `y ↦ y·e^y`: `lambertW0` with values in
`[-1, ∞)`, on `[-1/e, ∞)`, and `lambertWm1` with values in `(-∞, -1]`, on `[-1/e, 0)`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Lambertw0

/-- `W₀ x`: the `y ≥ -1` with `y·e^y = x` (`lambertW0_spec`), for `x ≥ -1/e`. -/
noncomputable def lambertW0 (x : ℝ) : ℝ :=
  Function.invFunOn (fun y => y * Real.exp y) (Set.Ici (-1)) x

/-- `W₋₁ x`: the `y ≤ -1` with `y·e^y = x` (`lambertWm1_spec`), for `-1/e ≤ x < 0`. -/
noncomputable def lambertWm1 (x : ℝ) : ℝ :=
  Function.invFunOn (fun y => y * Real.exp y) (Set.Iic (-1)) x

theorem lambertW0_spec {x : ℝ} (h : -(Real.exp 1)⁻¹ ≤ x) :
    -1 ≤ lambertW0 x ∧ lambertW0 x * Real.exp (lambertW0 x) = x := by
  have hc : ContinuousOn (fun y : ℝ => y * Real.exp y) (Set.Icc (-1) (max x 0)) := by fun_prop
  have hle : (-1 : ℝ) ≤ max x 0 := le_max_of_le_right (by norm_num)
  have h2 : x ≤ max x 0 * Real.exp (max x 0) := by
    rcases le_total x 0 with h0 | h0
    · rw [max_eq_right h0, zero_mul]; exact h0
    · rw [max_eq_left h0]; exact le_mul_of_one_le_right h0 (Real.one_le_exp h0)
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc hle hc
    (show x ∈ Set.Icc _ _ from ⟨by simp only [Real.exp_neg]; linarith only [h], h2⟩)
  have hex : ∃ a ∈ Set.Ici (-1 : ℝ), (fun y => y * Real.exp y) a = x := ⟨y, hy.1, e⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem lambertWm1_spec {x : ℝ} (h : -(Real.exp 1)⁻¹ ≤ x) (h0 : x < 0) :
    lambertWm1 x ≤ -1 ∧ lambertWm1 x * Real.exp (lambertWm1 x) = x := by
  -- `y = 2·log(-x) - 2`: `-y·e^y ≤ -x`
  set l := Real.log (-x) with hl
  have hx : Real.exp l = -x := Real.exp_log (by linarith only [h0])
  have hl1 : l ≤ -1 := by
    have : Real.log (-x) ≤ Real.log (Real.exp (-1)) := Real.log_le_log (by linarith only [h0]) (by
      rw [Real.exp_neg]; linarith only [h])
    rwa [Real.log_exp] at this
  have hb : x ≤ (2 * l - 2) * Real.exp (2 * l - 2) := by
    have e1 : Real.exp (2 * l - 2) = Real.exp l * Real.exp (l - 2) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : (2 - 2 * l) * Real.exp (l - 2) ≤ 1 := by
      have a := Real.add_one_le_exp (2 - l)
      have b : Real.exp (l - 2) * Real.exp (2 - l) = 1 := by rw [← Real.exp_add]; simp
      have c := Real.exp_pos (l - 2)
      have q := Real.quadratic_le_exp_of_nonneg (x := 2 - l) (by linarith only [hl1])
      have d : 2 - 2 * l ≤ Real.exp (2 - l) := by nlinarith only [q, hl1]
      calc _ ≤ Real.exp (2 - l) * Real.exp (l - 2) := mul_le_mul_of_nonneg_right d c.le
        _ = 1 := by rw [mul_comm]; exact b
    rw [e1, hx]
    nlinarith only [e2, h0]
  have hc : ContinuousOn (fun y : ℝ => y * Real.exp y) (Set.Icc (2 * l - 2) (-1)) := by fun_prop
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc' (by linarith only [hl1]) hc
    (show x ∈ Set.Icc _ _ from ⟨by simp only [Real.exp_neg]; linarith only [h], hb⟩)
  have hex : ∃ a ∈ Set.Iic (-1 : ℝ), (fun y => y * Real.exp y) a = x := ⟨y, hy.2, e⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-! ## A value from its equation in logarithms -/

private theorem log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ (a - b) / b := by
  rw [← Real.log_div ha.ne' hb.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans (le_of_eq ?_)
  field_simp

/-- `log y + y`: a shift `S` of the value moves `y` by at most `|S|`. -/
theorem near_plus {p w S : ℝ} (hp : 0 < p) (hw : 0 < w)
    (h : Real.log p + p = Real.log w + w + S) : |p - w| ≤ |S| := by
  rcases le_total p w with k | k
  · have := Real.log_le_log hp k
    rw [abs_of_nonpos (sub_nonpos.2 k)]
    exact le_trans (by linarith only [this, h]) (neg_le_abs S)
  · have := Real.log_le_log hw k
    rw [abs_of_nonneg (sub_nonneg.2 k)]
    exact le_trans (by linarith only [this, h]) (le_abs_self S)

/-- `log y - y` below its maximum at `1`: with `p ≤ 1 - g` a shift within `B` moves `y` by at most
`4·B/g`. -/
theorem near_below {p w S g B : ℝ} (hp : 0 < p) (hw : 0 < w) (hw1 : w ≤ 1) (hg : 0 < g)
    (hpg : p ≤ 1 - g) (hB : 0 < B) (hSB : |S| ≤ B) (hS : 4 * B / g ≤ g / 2)
    (h : Real.log p - p = Real.log w - w + S) : |p - w| ≤ 4 * B / g := by
  set η := 4 * B / g with hη
  have hη0 : 0 < η := by positivity
  have hSg : B = η * g / 4 := by rw [hη]; field_simp
  obtain ⟨s1, s2⟩ := abs_le.1 hSB
  have hηg := mul_pos hη0 hg
  rcases le_total p w with k | k
  · rw [abs_of_nonpos (sub_nonpos.2 k)]
    by_contra hlt
    push Not at hlt
    have hm : 0 < p + η := by linarith only [hp, hη0]
    have a := log_sub_le hp hm
    have b := log_sub_le hm hw
    have c1 : (p - (p + η)) / (p + η) ≤ -η * (1 + g / 2) := by
      rw [div_le_iff₀ hm]
      have : (1 + g / 2) * (p + η) ≤ 1 := by nlinarith only [hS, hpg, hg, hp, hη0]
      nlinarith only [this, hη0]
    have c2 : (p + η - w) / w ≤ p + η - w := by
      rw [div_le_iff₀ hw]; nlinarith only [hlt, hw1, hw]
    linarith only [a, b, c1, c2, h, s1, hSg, hηg]
  · rw [abs_of_nonneg (sub_nonneg.2 k)]
    have a := log_sub_le hw hp
    have c : (w - p) / p ≤ -(p - w) * (1 + g) := by
      rw [div_le_iff₀ hp]
      have : (1 + g) * p ≤ 1 := by nlinarith only [hpg, hg]
      nlinarith only [this, sub_nonneg.2 k]
    have d : (p - w) * g ≤ B := by linarith only [a, c, h, s2]
    rw [hη, le_div_iff₀ hg]; linarith only [d, hB]

/-- `log y - y` above `1`: with `1 + g ≤ p`, `g ≤ 1`, a shift within `B` moves `y` by at most
`8·B/g`. -/
theorem near_above {p w S g B : ℝ} (hw1 : 1 ≤ w) (hg : 0 < g) (hg1 : g ≤ 1) (hpg : 1 + g ≤ p)
    (hB : 0 < B) (hSB : |S| ≤ B) (hS : 8 * B / g ≤ g / 2)
    (h : Real.log p - p = Real.log w - w + S) : |p - w| ≤ 8 * B / g := by
  set η := 8 * B / g with hη
  have hη0 : 0 < η := by positivity
  have hSg : B = η * g / 8 := by rw [hη]; field_simp
  obtain ⟨s1, s2⟩ := abs_le.1 hSB
  have hηg := mul_pos hη0 hg
  have hw : 0 < w := by linarith only [hw1]
  have hp : 0 < p := by linarith only [hpg, hg]
  rcases le_total p w with k | k
  · rw [abs_of_nonpos (sub_nonpos.2 k)]
    have a := log_sub_le hw hp
    have c : (w - p) / p ≤ (w - p) * (1 - g / 2) := by
      rw [div_le_iff₀ hp]
      have : 1 ≤ (1 - g / 2) * p := by nlinarith only [hpg, hg, hg1]
      nlinarith only [this, sub_nonneg.2 k]
    have d : (w - p) * (g / 2) ≤ B := by linarith only [a, c, h, s2]
    rw [hη, le_div_iff₀ hg]; linarith only [d, hB]
  · rw [abs_of_nonneg (sub_nonneg.2 k)]
    by_contra hlt
    push Not at hlt
    have hm1 : 1 + g / 2 ≤ p - η := by linarith only [hpg, hS]
    have hm : 0 < p - η := by linarith only [hm1, hg]
    have a := log_sub_le hp hm
    have b := log_sub_le hm hw
    have c1 : (p - (p - η)) / (p - η) ≤ η * (1 - g / 4) := by
      rw [div_le_iff₀ hm]
      have : 1 ≤ (1 - g / 4) * (p - η) := by nlinarith only [hm1, hg, hg1]
      nlinarith only [this, hη0]
    have c2 : (p - η - w) / w ≤ p - η - w := by
      rw [div_le_iff₀ hw]; nlinarith only [hlt, hw1]
    linarith only [a, b, c1, c2, h, s1, hSg, hηg]

/-- `log q + x·q = S` against `log b + x·b = 0`: near zero, `|x| ≤ 1/8`. -/
theorem near_ratio {q b x S : ℝ} (hq : 0 < q) (hb : 0 < b) (hq2 : q ≤ 2) (hb2 : b ≤ 2)
    (hx : |x| ≤ 1 / 8) (h : Real.log q + x * q = S) (h0 : Real.log b + x * b = 0) :
    |q - b| ≤ 4 * |S| := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨s1, s2⟩ := abs_le.1 (le_refl |S|)
  rcases le_total q b with k | k
  · rw [abs_of_nonpos (sub_nonpos.2 k)]
    have a := log_sub_le hq hb
    have c : (q - b) / b ≤ (q - b) / 2 := by
      rw [div_le_iff₀ hb]; nlinarith only [k, hb2]
    nlinarith only [a, c, h, h0, s1, s2, mul_nonneg (sub_nonneg.2 k) (by linarith only [x1] : 0 ≤ 1 / 8 + x)]
  · rw [abs_of_nonneg (sub_nonneg.2 k)]
    have a := log_sub_le hb hq
    have c : (b - q) / q ≤ (b - q) / 2 := by
      rw [div_le_iff₀ hq]; nlinarith only [k, hq2]
    nlinarith only [a, c, h, h0, s1, s2, mul_nonneg (sub_nonneg.2 k) (by linarith only [x1] : 0 ≤ 1 / 8 + x)]

end Mathri.Special.Lambertw0
