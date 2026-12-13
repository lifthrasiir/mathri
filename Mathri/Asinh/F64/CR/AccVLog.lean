/-
`log2 (V/2^376) + 2·ea` against `log2 u = 2·asinh a/log 2` in the accurate path of the binary64
`asinh_cr` (`asV_log`), and the range of `V` (`asV_range`), on real numbers. See
`Mathri.Asinh.F64.CR.AccV`.
-/
module

public import Mathri.Asinh.F64.CR.AccV

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `u = (a + √(1 + a²))² ≥ 1` for `a ≥ 0`, and `≥ 4` for `a ≥ 1`. -/
private theorem asU_ge {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ a + √(1 + a ^ 2) ∧ (1 ≤ a → 2 ≤ a + √(1 + a ^ 2)) := by
  have h1 : 1 ≤ √(1 + a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg a])
  refine ⟨by linarith only [h1, ha], fun h => ?_⟩
  have h2 : a ≤ √(1 + a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith only)
  linarith only [h2, h]

/-- **`V` against `u`**: `log2 (V/2^376) + log2 c²` within `2^-144·log2 u` of `log2 u`. -/
theorem asV_log {A S P2 a c : ℝ} (hA : 2 ^ 162 ≤ A) (hc : 0 < c) (ha : a * 2 ^ 188 = A * c)
    (hP : P2 * c ^ 2 = 2 ^ 376 ∨ (P2 = 0 ∧ 2 ^ 378 ≤ c ^ 2))
    (hS : |S - √(A * A + P2)| ≤ √(A * A + P2) / 2 ^ 145) :
    |Real.logb 2 ((2 * A * (A + S) + P2) / 2 ^ 376) + Real.logb 2 (c ^ 2) -
        Real.logb 2 ((a + √(1 + a ^ 2)) ^ 2)| ≤ Real.logb 2 ((a + √(1 + a ^ 2)) ^ 2) / 2 ^ 144 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have ha0 : 0 ≤ a := by
    have : 0 ≤ a * 2 ^ 188 := by rw [ha]; positivity
    exact nonneg_of_mul_nonneg_left this (by positivity)
  set u := (a + √(1 + a ^ 2)) ^ 2 with hud
  obtain ⟨hu1, hu2⟩ := asU_ge ha0
  have hu1' : 1 ≤ u := by rw [hud]; nlinarith only [hu1]
  have hu0 : 0 < u := by linarith only [hu1']
  set p : ℝ := 2 ^ 376 / c ^ 2 with hpd
  set Vx := 2 * A * (A + √(A * A + p)) + p with hVx
  have hVxu : Vx * c ^ 2 / 2 ^ 376 = u := asV_ident hc ha
  have hVx0 : 0 < Vx := by rw [hVx]; positivity
  set V := 2 * A * (A + S) + P2 with hVd
  -- `|V/Vx - 1| ≤ (4/3)·(1 - 1/u)/2^145`
  have hiu : 0 ≤ 1 - 1 / u := by
    rw [sub_nonneg, div_le_one hu0]; exact hu1'
  have hδ : |V / Vx - 1| ≤ 4 / 3 * (1 - 1 / u) / 2 ^ 145 := by
    rcases hP with h | ⟨h0, hc2⟩
    · have hp : P2 = p := by rw [hpd]; field_simp; linarith only [h]
      have := asV_delta1 hA0 hc ha h hS
      rw [hp] at this
      rw [hVd, hVx, hp]
      refine this.trans ?_
      have : (1 - 1 / u) / 2 ^ 145 ≤ 4 / 3 * (1 - 1 / u) / 2 ^ 145 := by
        have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4 / 3) hiu
        rw [one_mul] at this
        exact div_le_div_of_nonneg_right this (by positivity)
      exact this
    · rw [h0] at hS
      have := asV_delta2 hA hc2 hS
      rw [hVd, hVx, h0, hpd]
      refine this.trans ?_
      have hc189 : 2 ^ 189 ≤ c := by
        by_contra hn
        have := mul_lt_mul'' (not_le.1 hn) (not_le.1 hn) hc.le hc.le
        norm_num at this hc2; nlinarith only [this, hc2]
      have ha1 : 1 ≤ a := by
        have := mul_le_mul hA hc189 (by positivity) hA0.le
        have e : (2 : ℝ) ^ 162 * 2 ^ 189 = 2 ^ 163 * 2 ^ 188 := by norm_num
        have : (2 : ℝ) ^ 163 * 2 ^ 188 ≤ a * 2 ^ 188 := by rw [ha, ← e]; exact this
        have := le_of_mul_le_mul_right this (by positivity)
        linarith only [this, (by norm_num : (1 : ℝ) ≤ 2 ^ 163)]
      have hu4 : 4 ≤ u := by rw [hud]; nlinarith only [hu2 ha1]
      have : 3 / 4 ≤ 1 - 1 / u := by
        have : 1 / u ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hu4
        linarith only [this]
      have : (1 : ℝ) ≤ 4 / 3 * (1 - 1 / u) := by linarith only [this]
      exact div_le_div_of_nonneg_right this (by positivity)
  set δ := V / Vx - 1 with hδd
  have hδ1 : |δ| ≤ 1 / 256 := by
    refine hδ.trans ?_
    have : 1 - 1 / u ≤ 1 := by have := one_div_pos.2 hu0; linarith only [this]
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 4 / 3))
      (by positivity : (0 : ℝ) ≤ 2 ^ 145)
    linarith only [this, (by norm_num : (4 : ℝ) / 3 * 1 / 2 ^ 145 ≤ 1 / 256)]
  have h1δ : 0 < 1 + δ := by linarith only [(abs_le.1 hδ1).1]
  -- the logarithm
  have hsplit : V / 2 ^ 376 * c ^ 2 = u * (1 + δ) := by
    rw [hδd, ← hVxu]; field_simp; ring
  have hVpos : 0 < V / 2 ^ 376 := by
    have : 0 < u * (1 + δ) := mul_pos hu0 h1δ
    rw [← hsplit] at this
    exact pos_of_mul_pos_left this (by positivity)
  have e : Real.logb 2 (V / 2 ^ 376) + Real.logb 2 (c ^ 2) - Real.logb 2 u =
      Real.logb 2 (1 + δ) := by
    rw [← Real.logb_mul hVpos.ne' (by positivity), hsplit, Real.logb_mul hu0.ne' h1δ.ne']; ring
  rw [e]
  have hl := Mathri.Real.abs_logb2_one_add_le hδ1
  have hlu : (1 - 1 / u) / Real.log 2 ≤ Real.logb 2 u := by
    rw [Mathri.Real.logb2_eq]
    exact div_le_div_of_nonneg_right (by have := (Mathri.Real.log_bounds hu0).1; exact this)
      Mathri.Real.log2_pos.le
  have hL := Mathri.Real.log2_lt
  have hL0 := Mathri.Real.log2_pos
  have h2 : (1 - 1 / u) * (10000 / 6932) ≤ (1 - 1 / u) / Real.log 2 := by
    rw [le_div_iff₀ hL0]
    have : (1 - 1 / u) * (10000 / 6932) * Real.log 2 ≤ (1 - 1 / u) * (10000 / 6932) * (6932 / 10000) :=
      mul_le_mul_of_nonneg_left hL.le (by positivity)
    linarith only [this]
  have h3 : 1449 / 1000 * |δ| ≤ 1449 / 1000 * (4 / 3 * (1 - 1 / u) / 2 ^ 145) :=
    mul_le_mul_of_nonneg_left hδ (by norm_num)
  have h4 : 1449 / 1000 * (4 / 3 * (1 - 1 / u) / 2 ^ 145) ≤ (1 - 1 / u) * (10000 / 6932) / 2 ^ 144 := by
    have : 1449 / 1000 * (4 / 3 * (1 - 1 / u) / 2 ^ 145) =
        (1 - 1 / u) * (1449 / 1000 * (4 / 3) / 2) / 2 ^ 144 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hiu) (by positivity)
  have h5 : (1 - 1 / u) * (10000 / 6932) / 2 ^ 144 ≤ Real.logb 2 u / 2 ^ 144 :=
    div_le_div_of_nonneg_right (h2.trans hlu) (by positivity)
  linarith only [hl, h3, h4, h5]

/-- **The range of `V`**: `2^376 + 2^350 ≤ V < 2^381`. -/
theorem asV_range {A S P2 : ℝ} (hA0 : 2 ^ 162 ≤ A) (hA1 : A < 2 ^ 189) (hP0 : 0 ≤ P2)
    (hP1 : P2 ≤ 2 ^ 376) (hlow : P2 = 2 ^ 376 ∨ 2 ^ 188 ≤ A)
    (hS : |S - √(A * A + P2)| ≤ √(A * A + P2) / 2 ^ 145) :
    2 ^ 376 + 2 ^ 350 ≤ 2 * A * (A + S) + P2 ∧ 2 * A * (A + S) + P2 < 2 ^ 381 := by
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA0
  set s := √(A * A + P2) with hsd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨h1, h2⟩ := abs_le.1 hS
  have hS0 : s / 2 ≤ S := by
    have : s / 2 ^ 145 ≤ s / 2 := div_le_div_of_nonneg_left hs0 (by norm_num) (by norm_num)
    linarith only [h1, this]
  have hs1 : s < 9 / 4 * 2 ^ 188 := by
    rw [hsd, Real.sqrt_lt' (by positivity)]
    have : A * A < 2 ^ 189 * 2 ^ 189 := mul_lt_mul'' hA1 hA1 hA.le hA.le
    norm_num at this ⊢; linarith only [this, hP1]
  have hS1 : S < 23 / 10 * 2 ^ 188 := by
    have : s / 2 ^ 145 ≤ s / 2 ^ 10 := div_le_div_of_nonneg_left hs0 (by norm_num) (by norm_num)
    linarith only [h2, this, hs1]
  constructor
  · rcases hlow with h | h
    · have hs2 : 2 ^ 188 ≤ s := by
        rw [hsd]; refine Real.le_sqrt_of_sq_le ?_
        rw [h]; nlinarith only [hA]
      have : 2 * 2 ^ 162 * 2 ^ 187 ≤ 2 * A * S := by
        have := mul_le_mul hA0 (show (2 : ℝ) ^ 187 ≤ S by linarith only [hs2, hS0])
          (by positivity) hA.le
        linarith only [this]
      have e : (2 : ℝ) * 2 ^ 162 * 2 ^ 187 = 2 ^ 350 := by norm_num
      have : 0 ≤ 2 * A * A := by positivity
      linarith only [this, ‹2 * 2 ^ 162 * 2 ^ 187 ≤ 2 * A * S›, e, h]
    · have := mul_le_mul h h (by positivity) hA.le
      have : 0 ≤ 2 * A * S := mul_nonneg (by positivity) (by linarith only [hS0, hs0])
      have e : (2 : ℝ) * (2 ^ 188 * 2 ^ 188) = 2 ^ 376 + 2 ^ 376 := by norm_num
      nlinarith only [this, ‹(2 : ℝ) ^ 188 * 2 ^ 188 ≤ A * A›, e, hP0,
        (by norm_num : (2 : ℝ) ^ 350 ≤ 2 ^ 376)]
  · have hAS : A + S < 43 / 10 * 2 ^ 188 := by linarith only [hA1, hS1]
    have : 2 * A * (A + S) < 2 ^ 190 * (43 / 10 * 2 ^ 188) :=
      mul_lt_mul'' (by linarith only [hA1]) hAS (by positivity) (by linarith only [hS0, hs0, hA])
    have e : (2 : ℝ) ^ 190 * (43 / 10 * 2 ^ 188) + 2 ^ 376 < 2 ^ 381 := by norm_num
    linarith only [this, e, hP1]

end Mathri.Asinh
