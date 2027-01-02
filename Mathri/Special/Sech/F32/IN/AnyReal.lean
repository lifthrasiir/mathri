/-
The real facts behind the programs of the caller's mode of `sechf`, `cschf` and `cothf`: `csch` and `coth`
below `2^-6` by their series (`csch_series`, `coth_series`), `e^83 ≤ 2^120`, and the cancellation of
`e^(2x) - 1` above `2^-6`.
-/
module

public import Mathri.Special.Sech.Spec
import Mathri.Special.Sech.F32.Real

@[expose] public section

namespace Mathri.Special.Sech.Try

set_option exponentiation.threshold 2000

theorem exp_83 : Real.exp 83 ≤ 2 ^ 120 := by
  have h := Real.log_two_gt_d9
  have e : (2 : ℝ) ^ 120 = Real.exp (120 * Real.log 2) := by
    rw [show (120 : ℝ) = ((120 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  rw [e]
  exact Real.exp_le_exp.2 (by norm_num at h; linarith only [h])

/-- `sinh` and `cosh` by their terms up to `a⁵` and `a⁴`. -/
private theorem series {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 64) :
    |Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120)| ≤ a * (1 / 2 ^ 47) ∧
      |Real.cosh a - (1 + a ^ 2 / 2 + a ^ 4 / 24)| ≤ 1 / 2 ^ 45 := by
  have ha : |a| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num)
  have b1 := Real.exp_bound (x := a) ha (n := 7) (by norm_num)
  have b2 := Real.exp_bound (x := -a) (by rw [abs_neg]; exact ha) (n := 7) (by norm_num)
  rw [abs_neg] at b2
  rw [abs_of_nonneg h0] at b1 b2
  have es : ∑ i ∈ Finset.range 7, a ^ i / (i.factorial : ℝ) +
      ∑ i ∈ Finset.range 7, (-a) ^ i / (i.factorial : ℝ) =
      2 * (1 + a ^ 2 / 2 + a ^ 4 / 24 + a ^ 6 / 720) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have ed : ∑ i ∈ Finset.range 7, a ^ i / (i.factorial : ℝ) -
      ∑ i ∈ Finset.range 7, (-a) ^ i / (i.factorial : ℝ) = 2 * (a + a ^ 3 / 6 + a ^ 5 / 120) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have p6 : a ^ 6 ≤ a * (1 / 2 ^ 30) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h0 h1 5).trans (by norm_num)) h0
  have p6' : a ^ 6 ≤ 1 / 2 ^ 36 := (pow_le_pow_left₀ h0 h1 6).trans (by norm_num)
  have p7 : a ^ 7 ≤ a * (1 / 2 ^ 36) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left p6' h0
  have p7' : a ^ 7 ≤ 1 / 2 ^ 42 := (pow_le_pow_left₀ h0 h1 7).trans (by norm_num)
  have k : ((Nat.succ 7 : ℕ) : ℝ) / ((Nat.factorial 7 : ℝ) * ((7 : ℕ) : ℝ)) = 8 / 35280 := by
    simp only [Nat.factorial]; push_cast; norm_num
  rw [k] at b1 b2
  obtain ⟨x1, x2⟩ := abs_le.1 b1
  obtain ⟨y1, y2⟩ := abs_le.1 b2
  have q6 : 0 ≤ a ^ 6 := pow_nonneg h0 6
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor
  · rw [abs_le]
    constructor <;> norm_num at p7 p7' ⊢ <;> linarith only [x1, x2, y1, y2, ed, p7, h0]
  · rw [abs_le]
    constructor <;> norm_num at p6' p7' ⊢ <;> linarith only [x1, x2, y1, y2, es, p6', p7', q6]

/-- **`csch a` below `2^-6`**: within `2^-43` of `(1 - a²/6 + 7a⁴/360)/a`, relatively. -/
theorem csch_series {a c1 c3 : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 64) (hc1 : |c1 - -(1 / 6)| ≤ 1 / 2 ^ 55)
    (hc3 : |c3 - 7 / 360| ≤ 1 / 2 ^ 55) :
    |a⁻¹ * (1 + c1 * a ^ 2 + c3 * a ^ 4) - cschR a| ≤ 1 / 2 ^ 43 * cschR a := by
  have hs : a ≤ Real.sinh a := Real.self_le_sinh_iff.2 h0.le
  have hS : 0 < Real.sinh a := h0.trans_le hs
  have e := (series h0.le h1).1
  set p := 1 + c1 * a ^ 2 + c3 * a ^ 4 with hp
  have z0 : 0 ≤ a ^ 2 := sq_nonneg a
  have z1 : a ^ 2 ≤ 1 / 2 ^ 12 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have z2 : a ^ 4 ≤ 1 / 2 ^ 24 := (pow_le_pow_left₀ h0.le h1 4).trans (by norm_num)
  have q4 : 0 ≤ a ^ 4 := pow_nonneg h0.le 4
  obtain ⟨d1, d2⟩ := abs_le.1 hc1
  obtain ⟨e1, e2⟩ := abs_le.1 hc3
  have hp2 : |p| ≤ 2 := by
    have m1 : |c1 * a ^ 2| ≤ 1 / 2 * (1 / 2 ^ 12) := by
      rw [abs_mul, abs_of_nonneg z0]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [d1, d2]) z1 z0 (by norm_num)
    have m3 : |c3 * a ^ 4| ≤ 1 / 2 * (1 / 2 ^ 24) := by
      rw [abs_mul, abs_of_nonneg q4]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [e1, e2]) z2 q4 (by norm_num)
    rw [hp, abs_le]
    obtain ⟨n1, n2⟩ := abs_le.1 m1
    obtain ⟨n3, n4⟩ := abs_le.1 m3
    constructor <;> linarith only [n1, n2, n3, n4]
  -- `p·S(a) - 1` for the truncated series `S` of `sinh a / a`
  have hm : |p * (1 + a ^ 2 / 6 + a ^ 4 / 120) - 1| ≤ 1 / 2 ^ 44 := by
    have ex : p * (1 + a ^ 2 / 6 + a ^ 4 / 120) - 1 =
        (c1 - -(1 / 6)) * (a ^ 2 * (1 + a ^ 2 / 6 + a ^ 4 / 120)) +
        (c3 - 7 / 360) * (a ^ 4 * (1 + a ^ 2 / 6 + a ^ 4 / 120)) +
        a ^ 6 * (7 / 2160 - 1 / 720 + 7 / 43200 * a ^ 2) := by rw [hp]; ring
    have p6 : a ^ 6 ≤ 1 / 2 ^ 36 := (pow_le_pow_left₀ h0.le h1 6).trans (by norm_num)
    have q6 : 0 ≤ a ^ 6 := pow_nonneg h0.le 6
    have w : 1 + a ^ 2 / 6 + a ^ 4 / 120 ≤ 2 := by linarith only [z1, z2]
    have w0 : 0 ≤ 1 + a ^ 2 / 6 + a ^ 4 / 120 := by linarith only [z0, q4]
    have m1 : |(c1 - -(1 / 6)) * (a ^ 2 * (1 + a ^ 2 / 6 + a ^ 4 / 120))| ≤ 1 / 2 ^ 55 * (1 / 2 ^ 12 * 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg z0 w0)]
      exact mul_le_mul hc1 (mul_le_mul z1 w w0 (by norm_num)) (mul_nonneg z0 w0) (by norm_num)
    have m3 : |(c3 - 7 / 360) * (a ^ 4 * (1 + a ^ 2 / 6 + a ^ 4 / 120))| ≤ 1 / 2 ^ 55 * (1 / 2 ^ 24 * 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg q4 w0)]
      exact mul_le_mul hc3 (mul_le_mul z2 w w0 (by norm_num)) (mul_nonneg q4 w0) (by norm_num)
    have m5 : |a ^ 6 * (7 / 2160 - 1 / 720 + 7 / 43200 * a ^ 2)| ≤ 1 / 2 ^ 36 * (1 / 500) := by
      rw [abs_mul, abs_of_nonneg q6, abs_of_nonneg (by linarith only [z0])]
      exact mul_le_mul p6 (by linarith only [z1]) (by linarith only [z0]) (by norm_num)
    rw [ex]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add m1 m3)) m5).trans ?_)
    norm_num
  have key : |p * Real.sinh a - a| ≤ a * (1 / 2 ^ 43) := by
    have m1 := mul_le_mul_of_nonneg_left hm h0.le
    have m2 : |p * (Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120))| ≤ 2 * (a * (1 / 2 ^ 47)) := by
      rw [abs_mul]; exact mul_le_mul hp2 e (abs_nonneg _) (by norm_num)
    have ex : p * Real.sinh a - a = a * (p * (1 + a ^ 2 / 6 + a ^ 4 / 120) - 1) +
        p * (Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120)) := by ring
    rw [ex]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos h0]
    norm_num at m1 m2 ⊢
    linarith only [m1, m2, h0]
  have ex : a⁻¹ * p - cschR a = (p * Real.sinh a - a) / (a * Real.sinh a) := by
    unfold cschR; field_simp [h0.ne', hS.ne']
  rw [ex, abs_div, abs_of_pos (mul_pos h0 hS), div_le_iff₀ (mul_pos h0 hS)]
  have er : 1 / 2 ^ 43 * cschR a * (a * Real.sinh a) = a * (1 / 2 ^ 43) := by
    unfold cschR; field_simp [hS.ne']
  rw [er]; exact key

/-- **`coth a` below `2^-6`**: within `2^-43` of `(1 + a²/3 - a⁴/45)/a`, relatively. -/
theorem coth_series {a c1 c3 : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 64) (hc1 : |c1 - 1 / 3| ≤ 1 / 2 ^ 55)
    (hc3 : |c3 - -(1 / 45)| ≤ 1 / 2 ^ 55) :
    |a⁻¹ * (1 + c1 * a ^ 2 + c3 * a ^ 4) - cothR a| ≤ 1 / 2 ^ 43 * cothR a := by
  have hs : a ≤ Real.sinh a := Real.self_le_sinh_iff.2 h0.le
  have hS : 0 < Real.sinh a := h0.trans_le hs
  have hC : 1 ≤ Real.cosh a := Real.one_le_cosh a
  obtain ⟨e, ec⟩ := series h0.le h1
  set p := 1 + c1 * a ^ 2 + c3 * a ^ 4 with hp
  have z0 : 0 ≤ a ^ 2 := sq_nonneg a
  have z1 : a ^ 2 ≤ 1 / 2 ^ 12 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have z2 : a ^ 4 ≤ 1 / 2 ^ 24 := (pow_le_pow_left₀ h0.le h1 4).trans (by norm_num)
  have q4 : 0 ≤ a ^ 4 := pow_nonneg h0.le 4
  obtain ⟨d1, d2⟩ := abs_le.1 hc1
  obtain ⟨e1, e2⟩ := abs_le.1 hc3
  have hp2 : |p| ≤ 2 := by
    have m1 : |c1 * a ^ 2| ≤ 1 / 2 * (1 / 2 ^ 12) := by
      rw [abs_mul, abs_of_nonneg z0]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [d1, d2]) z1 z0 (by norm_num)
    have m3 : |c3 * a ^ 4| ≤ 1 / 2 * (1 / 2 ^ 24) := by
      rw [abs_mul, abs_of_nonneg q4]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [e1, e2]) z2 q4 (by norm_num)
    rw [hp, abs_le]
    obtain ⟨n1, n2⟩ := abs_le.1 m1
    obtain ⟨n3, n4⟩ := abs_le.1 m3
    constructor <;> linarith only [n1, n2, n3, n4]
  have hm : |p * (1 + a ^ 2 / 6 + a ^ 4 / 120) - (1 + a ^ 2 / 2 + a ^ 4 / 24)| ≤ 1 / 2 ^ 44 := by
    have ex : p * (1 + a ^ 2 / 6 + a ^ 4 / 120) - (1 + a ^ 2 / 2 + a ^ 4 / 24) =
        (c1 - 1 / 3) * (a ^ 2 * (1 + a ^ 2 / 6 + a ^ 4 / 120)) +
        (c3 - -(1 / 45)) * (a ^ 4 * (1 + a ^ 2 / 6 + a ^ 4 / 120)) +
        a ^ 6 * (1 / 360 - 1 / 270 - 1 / 5400 * a ^ 2) := by rw [hp]; ring
    have p6 : a ^ 6 ≤ 1 / 2 ^ 36 := (pow_le_pow_left₀ h0.le h1 6).trans (by norm_num)
    have q6 : 0 ≤ a ^ 6 := pow_nonneg h0.le 6
    have w : 1 + a ^ 2 / 6 + a ^ 4 / 120 ≤ 2 := by linarith only [z1, z2]
    have w0 : 0 ≤ 1 + a ^ 2 / 6 + a ^ 4 / 120 := by linarith only [z0, q4]
    have m1 : |(c1 - 1 / 3) * (a ^ 2 * (1 + a ^ 2 / 6 + a ^ 4 / 120))| ≤ 1 / 2 ^ 55 * (1 / 2 ^ 12 * 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg z0 w0)]
      exact mul_le_mul hc1 (mul_le_mul z1 w w0 (by norm_num)) (mul_nonneg z0 w0) (by norm_num)
    have m3 : |(c3 - -(1 / 45)) * (a ^ 4 * (1 + a ^ 2 / 6 + a ^ 4 / 120))| ≤ 1 / 2 ^ 55 * (1 / 2 ^ 24 * 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg q4 w0)]
      exact mul_le_mul hc3 (mul_le_mul z2 w w0 (by norm_num)) (mul_nonneg q4 w0) (by norm_num)
    have m5 : |a ^ 6 * (1 / 360 - 1 / 270 - 1 / 5400 * a ^ 2)| ≤ 1 / 2 ^ 36 * (1 / 500) := by
      rw [abs_mul, abs_of_nonneg q6]
      exact mul_le_mul p6 (by rw [abs_le]; constructor <;> linarith only [z0, z1]) (abs_nonneg _)
        (by norm_num)
    rw [ex]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add m1 m3)) m5).trans ?_)
    norm_num
  -- `p·sinh a - a·cosh a`
  have key : |p * Real.sinh a - a * Real.cosh a| ≤ a * (1 / 2 ^ 43) := by
    have m1 := mul_le_mul_of_nonneg_left hm h0.le
    have m2 : |p * (Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120))| ≤ 2 * (a * (1 / 2 ^ 47)) := by
      rw [abs_mul]; exact mul_le_mul hp2 e (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul_of_nonneg_left ec h0.le
    have ex : p * Real.sinh a - a * Real.cosh a =
        a * (p * (1 + a ^ 2 / 6 + a ^ 4 / 120) - (1 + a ^ 2 / 2 + a ^ 4 / 24)) +
        p * (Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120)) -
        a * (Real.cosh a - (1 + a ^ 2 / 2 + a ^ 4 / 24)) := by ring
    rw [ex]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul a (Real.cosh a - _), abs_of_pos h0]
    norm_num at m1 m2 m3 ⊢
    linarith only [m1, m2, m3, h0]
  have eR : cothR a = Real.cosh a / Real.sinh a := by
    unfold cothR; rw [Real.tanh_eq_sinh_div_cosh, inv_div]
  have ex : a⁻¹ * p - cothR a = (p * Real.sinh a - a * Real.cosh a) / (a * Real.sinh a) := by
    rw [eR]; field_simp [h0.ne', hS.ne']
  rw [ex, abs_div, abs_of_pos (mul_pos h0 hS), div_le_iff₀ (mul_pos h0 hS)]
  have er : 1 / 2 ^ 43 * cothR a * (a * Real.sinh a) = a * (1 / 2 ^ 43) * Real.cosh a := by
    rw [eR]; field_simp [hS.ne']
  rw [er]
  exact key.trans (le_mul_of_one_le_right (mul_nonneg h0.le (by norm_num)) hC)

/-- From `|x| = 2^-6` on, `e^(2x) - 1` loses at most a factor of `33` to its terms. -/
theorem cancel33 {x : ℝ} (h : 1 / 64 ≤ |x|) : Real.exp x ^ 2 ≤ 33 * |Real.exp x ^ 2 - 1| := by
  have e : Real.exp x ^ 2 = Real.exp (2 * x) := by rw [sq, ← Real.exp_add, two_mul]
  rw [e]
  have E := Real.exp_pos (2 * x)
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    have g : 33 / 32 ≤ Real.exp (2 * x) := by
      have := Real.add_one_le_exp (2 * x)
      linarith only [this, h]
    rw [abs_of_nonneg (by linarith only [g])]
    linarith only [g]
  · rw [abs_of_neg hx] at h
    have g : Real.exp (2 * x) ≤ 32 / 33 := by
      have h1 := Real.add_one_le_exp (-(2 * x))
      rw [Real.exp_neg] at h1
      have h2 : 33 / 32 ≤ (Real.exp (2 * x))⁻¹ := by linarith only [h1, h]
      have := mul_le_mul_of_nonneg_left h2 E.le
      rw [mul_inv_cancel₀ E.ne'] at this
      linarith only [this]
    rw [abs_of_neg (by linarith only [g])]
    linarith only [g, E]

end Mathri.Special.Sech.Try
