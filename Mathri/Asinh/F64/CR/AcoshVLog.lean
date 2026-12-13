/-
`log2 (V/2^376) + 2·ea` against `log2 u = 2·acosh a/log 2` in the accurate path of the binary64
`acosh_cr` (`acCRV_log`), and the range of `V` (`acCRV_range`), on real numbers. See
`Mathri.Asinh.F64.CR.AcoshV`.
-/
module

public import Mathri.Asinh.F64.CR.AcoshV

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `a + √(a² - 1) ≥ 1` for `a ≥ 1`, and `≥ 2` for `a ≥ 2`. -/
private theorem acCRU_ge {a : ℝ} (ha : 1 ≤ a) :
    1 ≤ a + √(a ^ 2 - 1) ∧ (2 ≤ a → 2 ≤ a + √(a ^ 2 - 1)) := by
  have h0 := Real.sqrt_nonneg (a ^ 2 - 1)
  exact ⟨by linarith only [h0, ha], fun h => by linarith only [h0, h]⟩

/-- **`V` against `u`**: `log2 (V/2^376) + log2 c²` within `2^-144·log2 u` of `log2 u`. -/
theorem acCRV_log {A S P2 a c : ℝ} (hA : 2 ^ 162 ≤ A) (hc : 0 < c) (ha1 : 1 ≤ a)
    (ha : a * 2 ^ 188 = A * c) (hP : P2 * c ^ 2 = 2 ^ 376 ∨ (P2 = 0 ∧ 2 ^ 378 ≤ c ^ 2))
    (hS : |S - √(A * A - P2)| ≤ √(A * A - P2) / 2 ^ 145) :
    |Real.logb 2 ((2 * A * (A + S) - P2) / 2 ^ 376) + Real.logb 2 (c ^ 2) -
        Real.logb 2 ((a + √(a ^ 2 - 1)) ^ 2)| ≤ Real.logb 2 ((a + √(a ^ 2 - 1)) ^ 2) / 2 ^ 144 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  set u := (a + √(a ^ 2 - 1)) ^ 2 with hud
  obtain ⟨hu1, hu2⟩ := acCRU_ge ha1
  have hu1' : 1 ≤ u := by rw [hud]; nlinarith only [hu1]
  have hu0 : 0 < u := by linarith only [hu1']
  set p : ℝ := 2 ^ 376 / c ^ 2 with hpd
  set Vx := 2 * A * (A + √(A * A - p)) - p with hVx
  have hVxu : Vx * c ^ 2 / 2 ^ 376 = u := acCRV_ident hc ha1 ha
  have hVx0 : 0 < Vx := by
    have : 0 < Vx * c ^ 2 / 2 ^ 376 := by rw [hVxu]; exact hu0
    have h2 : 0 < Vx * c ^ 2 := by
      have := mul_pos this (by positivity : (0 : ℝ) < 2 ^ 376)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    exact pos_of_mul_pos_left h2 (by positivity)
  set V := 2 * A * (A + S) - P2 with hVd
  -- `|V/Vx - 1| ≤ (4/3)·(1 - 1/u)/2^145`
  have hiu : 0 ≤ 1 - 1 / u := by
    rw [sub_nonneg, div_le_one hu0]; exact hu1'
  have hδ : |V / Vx - 1| ≤ 4 / 3 * (1 - 1 / u) / 2 ^ 145 := by
    rcases hP with h | ⟨h0, hc2⟩
    · have hp : P2 = p := by rw [hpd]; field_simp; linarith only [h]
      have := acCRV_delta1 hA0 hc ha1 ha h hS
      rw [hp] at this
      rw [hVd, hVx, hp]
      refine this.trans ?_
      have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4 / 3) hiu
      rw [one_mul] at this
      exact div_le_div_of_nonneg_right this (by positivity)
    · rw [h0] at hS
      have := acCRV_delta2 hA hc2 hS
      rw [hVd, hVx, h0, hpd]
      refine this.trans ?_
      have hc189 : 2 ^ 189 ≤ c := by
        by_contra hn
        have := mul_lt_mul'' (not_le.1 hn) (not_le.1 hn) hc.le hc.le
        norm_num at this hc2; nlinarith only [this, hc2]
      have ha2 : 2 ≤ a := by
        have := mul_le_mul hA hc189 (by positivity) hA0.le
        have e : (2 : ℝ) ^ 162 * 2 ^ 189 = 2 ^ 163 * 2 ^ 188 := by norm_num
        have : (2 : ℝ) ^ 163 * 2 ^ 188 ≤ a * 2 ^ 188 := by rw [ha, ← e]; exact this
        have := le_of_mul_le_mul_right this (by positivity)
        linarith only [this, (by norm_num : (2 : ℝ) ≤ 2 ^ 163)]
      have hu4 : 4 ≤ u := by rw [hud]; nlinarith only [hu2 ha2]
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

/-- **The range of `V`**: `2^376 + 2^350 ≤ V < 2^381`, for `A ≥ 2^188` and `P2 = 2^376` with
`A ≥ 2^188 + 2^136` (`x ≥ 1 + 2^-52`), or `P2 ≤ 2^374`. -/
theorem acCRV_range {A S P2 : ℝ} (hA0 : 2 ^ 188 ≤ A) (hA1 : A < 2 ^ 189) (hP0 : 0 ≤ P2)
    (hlow : (P2 = 2 ^ 376 ∧ 2 ^ 188 + 2 ^ 136 ≤ A) ∨ P2 ≤ 2 ^ 374)
    (hS : |S - √(A * A - P2)| ≤ √(A * A - P2) / 2 ^ 145) :
    2 ^ 376 + 2 ^ 350 ≤ 2 * A * (A + S) - P2 ∧ 2 * A * (A + S) - P2 < 2 ^ 381 := by
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA0
  have hAA : (2 : ℝ) ^ 376 ≤ A * A := by
    have := mul_le_mul hA0 hA0 (by positivity) hA.le; norm_num at this ⊢; linarith only [this]
  have hP1 : P2 ≤ 2 ^ 376 := by
    rcases hlow with ⟨h, -⟩ | h
    · exact h.le
    · linarith only [h]
  set s := √(A * A - P2) with hsd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨h1, h2⟩ := abs_le.1 hS
  have hS0 : s / 2 ≤ S := by
    have : s / 2 ^ 145 ≤ s / 2 := div_le_div_of_nonneg_left hs0 (by norm_num) (by norm_num)
    linarith only [h1, this]
  have hsA : s ≤ A := by
    rw [hsd, Real.sqrt_le_left hA.le]; nlinarith only [hP0]
  have hS1 : S < 21 / 10 * 2 ^ 188 := by
    have : s / 2 ^ 145 ≤ s / 2 ^ 10 := div_le_div_of_nonneg_left hs0 (by norm_num) (by norm_num)
    have k : (2 : ℝ) ^ 189 / 2 ^ 10 + 2 ^ 189 < 21 / 10 * 2 ^ 188 := by norm_num
    have : s / 2 ^ 10 ≤ 2 ^ 189 / 2 ^ 10 :=
      div_le_div_of_nonneg_right (by linarith only [hsA, hA1]) (by norm_num)
    linarith only [h2, ‹s / 2 ^ 145 ≤ s / 2 ^ 10›, this, hsA, hA1, k]
  constructor
  · have hAS : 0 ≤ 2 * A * S := mul_nonneg (by positivity) (by linarith only [hS0, hs0])
    rcases hlow with ⟨h, hA2⟩ | h
    · -- `s² = A² - 2^376 ≥ 2^325`, `S ≥ 2^161`
      have hs2 : 2 ^ 162 ≤ s := by
        rw [hsd]; refine Real.le_sqrt_of_sq_le ?_
        have := mul_le_mul hA2 hA2 (by positivity) hA.le
        rw [h]; norm_num at this ⊢; linarith only [this]
      have : 2 * 2 ^ 188 * 2 ^ 161 ≤ 2 * A * S := by
        have := mul_le_mul hA0 (show (2 : ℝ) ^ 161 ≤ S by linarith only [hs2, hS0])
          (by positivity) hA.le
        linarith only [this]
      have e : (2 : ℝ) * 2 ^ 188 * 2 ^ 161 = 2 ^ 350 := by norm_num
      have k : 2 * A * (A + S) - P2 = 2 * (A * A) - P2 + 2 * A * S := by ring
      rw [k]; linarith only [this, e, h, hAA]
    · have k : 2 * A * (A + S) - P2 = 2 * (A * A) - P2 + 2 * A * S := by ring
      rw [k]; linarith only [hAS, h, hAA, (by norm_num : (2 : ℝ) ^ 374 + 2 ^ 350 ≤ 2 ^ 376)]
  · have hAS : A + S < 41 / 10 * 2 ^ 188 := by linarith only [hA1, hS1]
    have : 2 * A * (A + S) < 2 ^ 190 * (41 / 10 * 2 ^ 188) :=
      mul_lt_mul'' (by linarith only [hA1]) hAS (by positivity) (by linarith only [hS0, hs0, hA])
    have e : (2 : ℝ) ^ 190 * (41 / 10 * 2 ^ 188) < 2 ^ 381 := by norm_num
    linarith only [this, e, hP0]

end Mathri.Asinh
