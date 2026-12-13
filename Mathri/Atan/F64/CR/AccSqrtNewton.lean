/-
The Newton step `arcRsqStep` of the binary64 `asin`/`acos` accurate path: with `u = y·√z` (`z =
wt/F`, `r = √z`), the step maps `|u - 1| ≤ b` to `|u' - 1| ≤ (8/5)·b² + 2/F`.
-/
module

public import Mathri.Atan.F64.CR.Acc

@[expose] public section

namespace Mathri.Atan

private theorem natDiv_mul_le (a b : ℕ) : ((a / b : ℕ) : ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

private theorem lt_natDiv_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) < ((a / b : ℕ) + 1) * b := by
  have h : a < (a / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hb
  exact_mod_cast h

/-- The exact step `u ↦ u·(3 - u²)/2` squares the error: `1 - u' = (3/2)ε² - ε³/2`. -/
private theorem rsq_exact {u b : ℝ} (hb : b ≤ 1 / 5) (hu : |u - 1| ≤ b) :
    |u * (3 - u ^ 2) / 2 - 1| ≤ 8 / 5 * b ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  have hid : u * (3 - u ^ 2) / 2 - 1 = -((u - 1) ^ 2 * (3 + (u - 1)) / 2) := by ring
  have he2 : (u - 1) ^ 2 ≤ b ^ 2 := sq_le_sq' h1 h2
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) hu
  have hm : (u - 1) ^ 2 * (3 + (u - 1)) ≤ b ^ 2 * (16 / 5) :=
    mul_le_mul he2 (by linarith only [h2, hb]) (by linarith only [h1, hb]) (sq_nonneg b)
  have hn : 0 ≤ (u - 1) ^ 2 * (3 + (u - 1)) :=
    mul_nonneg (sq_nonneg _) (by linarith only [h1, hb])
  rw [hid, abs_neg, abs_of_nonneg (by linarith only [hn])]
  linarith only [hm]

/-- The real core of `rsq_inner`. -/
private theorem rsq_inner_real {F r y p q : ℝ} (hF0 : 0 < F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hp1 : p * F ≤ y * y) (hp2 : y * y < (p + 1) * F)
    (hq1 : q * F ≤ r ^ 2 * F * p) (hq2 : r ^ 2 * F * p < (q + 1) * F) :
    q ≤ (y * r / F) ^ 2 * F ∧ (y * r / F) ^ 2 * F < q + 2 := by
  have hu2 : (y * r / F) ^ 2 * F = r ^ 2 * (y * y) / F := by field_simp
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr21 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have ha : r ^ 2 * (p * F) ≤ r ^ 2 * (y * y) := mul_le_mul_of_nonneg_left hp1 hr2
  have hb : r ^ 2 * (y * y) ≤ r ^ 2 * ((p + 1) * F) := mul_le_mul_of_nonneg_left hp2.le hr2
  rw [hu2]
  constructor
  · rw [le_div_iff₀ hF0]
    have h1 : q * F ≤ r ^ 2 * p * F := by linarith only [hq1]
    have h2 : q ≤ r ^ 2 * p := le_of_mul_le_mul_right h1 hF0
    have h3 := mul_le_mul_of_nonneg_right h2 hF0.le
    linarith only [h3, ha]
  · rw [div_lt_iff₀ hF0]
    have h1 : r ^ 2 * p * F < (q + 1) * F := by linarith only [hq2]
    have h3 := mul_le_mul_of_nonneg_right hr21 hF0.le
    linarith only [h1, h3, hb]

-- Unifying the powers `2 ^ 190 : ℝ` of different elaborations exceeds the default depth.
set_option maxRecDepth 4000 in
/-- The bounds of the inner product `q = wt·⌊y²/F⌋/F` of a step: `u²F - 2 < q ≤ u²F`. -/
private theorem rsq_inner {wt y : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : r ^ 2 * 2 ^ 190 = wt) :
    ((wt * (y * y / aF) / aF : ℕ) : ℝ) ≤ ((y : ℝ) * r / 2 ^ 190) ^ 2 * 2 ^ 190 ∧
    ((y : ℝ) * r / 2 ^ 190) ^ 2 * 2 ^ 190 < ((wt * (y * y / aF) / aF : ℕ) : ℝ) + 2 := by
  have hp1 : ((y * y / aF : ℕ) : ℝ) * 2 ^ 190 ≤ (y : ℝ) * y := by
    exact_mod_cast Nat.div_mul_le_self (y * y) aF
  have hp2 : (y : ℝ) * y < ((y * y / aF : ℕ) + 1) * 2 ^ 190 := by
    have h : y * y < (y * y / 2 ^ 190 + 1) * 2 ^ 190 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
    exact_mod_cast h
  have hq1 : ((wt * (y * y / aF) / aF : ℕ) : ℝ) * 2 ^ 190 ≤ wt * ((y * y / aF : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (wt * (y * y / aF)) aF
  have hq2 : (wt : ℝ) * ((y * y / aF : ℕ) : ℝ) < ((wt * (y * y / aF) / aF : ℕ) + 1) * 2 ^ 190 := by
    have h : wt * (y * y / 2 ^ 190) < (wt * (y * y / 2 ^ 190) / 2 ^ 190 + 1) * 2 ^ 190 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
    exact_mod_cast h
  generalize y * y / aF = p at hp1 hp2 hq1 hq2 ⊢
  generalize wt * p / aF = q at hq1 hq2 ⊢
  rw [← hr] at hq1 hq2
  refine rsq_inner_real (by positivity) hr0 hr1 hp1 hp2 ?_ ?_
  · linarith only [hq1]
  · linarith only [hq2]

/-- The real core of a step: `y' = ⌊y·(3F - q)/(2F)⌋` with `q` from `rsq_inner_real`. -/
private theorem rsq_step_real {F r y q y' b : ℝ} (hF0 : 0 < F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : b ≤ 1 / 5) (hy : |y * r / F - 1| ≤ b)
    (hq1 : q ≤ (y * r / F) ^ 2 * F) (hq2 : (y * r / F) ^ 2 * F < q + 2)
    (h1 : y' * (2 * F) ≤ y * (3 * F - q)) (h2 : y * (3 * F - q) < (y' + 1) * (2 * F)) :
    |y' * r / F - 1| ≤ 8 / 5 * b ^ 2 + 2 / F := by
  have hG := rsq_exact hb hy
  generalize hu : y * r / F = u at hy hq1 hq2 hG
  generalize hu' : y' * r / F = u'
  have hyr : y * r = u * F := by rw [← hu]; field_simp
  have hyr' : y' * r = u' * F := by rw [← hu']; field_simp
  obtain ⟨hb1, hb2⟩ := abs_le.mp hy
  have hu0 : 0 ≤ u := by linarith only [hb1, hb]
  have hu1 : u ≤ 6 / 5 := by linarith only [hb2, hb]
  have hN1 : u * (3 * F - u ^ 2 * F) ≤ u * (3 * F - q) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq1]) hu0
  have hN2 : u * (3 * F - q) ≤ u * (3 * F - u ^ 2 * F + 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq2]) hu0
  have a1 : y' * (2 * F) * r ≤ y * (3 * F - q) * r := mul_le_mul_of_nonneg_right h1 hr0
  have a1' : (2 * F * u') * F ≤ (u * (3 * F - q)) * F := by
    calc (2 * F * u') * F = 2 * F * (y' * r) := by rw [hyr']; ring
    _ = y' * (2 * F) * r := by ring
    _ ≤ y * (3 * F - q) * r := a1
    _ = (y * r) * (3 * F - q) := by ring
    _ = (u * (3 * F - q)) * F := by rw [hyr]; ring
  have a1'' : 2 * F * u' ≤ u * (3 * F - q) := le_of_mul_le_mul_right a1' hF0
  have a2 : y * (3 * F - q) * r ≤ (y' + 1) * (2 * F) * r := mul_le_mul_of_nonneg_right h2.le hr0
  have a2' : (u * (3 * F - q)) * F ≤ (2 * F * u' + 2 * r) * F := by
    calc (u * (3 * F - q)) * F = (y * r) * (3 * F - q) := by rw [hyr]; ring
    _ = y * (3 * F - q) * r := by ring
    _ ≤ (y' + 1) * (2 * F) * r := a2
    _ = 2 * F * (y' * r) + 2 * F * r := by ring
    _ = (2 * F * u' + 2 * r) * F := by rw [hyr']; ring
  have a2'' : u * (3 * F - q) ≤ 2 * F * u' + 2 * r := le_of_mul_le_mul_right a2' hF0
  have c1 : (u' - u * (3 - u ^ 2) / 2) * F ≤ 2 := by
    linarith only [a1'', hN2, hu1]
  have c2 : (u * (3 - u ^ 2) / 2 - u') * F ≤ 2 := by
    linarith only [a2'', hN1, hr1]
  have d1 : u' - u * (3 - u ^ 2) / 2 ≤ 2 / F := (le_div_iff₀ hF0).mpr c1
  have d2 : u * (3 - u ^ 2) / 2 - u' ≤ 2 / F := (le_div_iff₀ hF0).mpr c2
  obtain ⟨g1, g2⟩ := abs_le.mp hG
  rw [abs_le]
  constructor <;> linarith only [d1, d2, g1, g2]

-- Unifying the powers `2 ^ 190 : ℝ` of different elaborations exceeds the default depth.
set_option maxRecDepth 4000 in
/-- **A Newton step** of `1/√z` (`z = wt/F = r²`): `|y·r/F - 1| ≤ b ≤ 1/5` gives
`|y'·r/F - 1| ≤ (8/5)·b² + 2/F`. -/
private theorem arcRsqStep_err {wt y : ℕ} {r b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : r ^ 2 * 2 ^ 190 = wt) (hb : b ≤ 1 / 5) (hy : |(y : ℝ) * r / 2 ^ 190 - 1| ≤ b) :
    |(arcRsqStep wt y : ℝ) * r / 2 ^ 190 - 1| ≤ 8 / 5 * b ^ 2 + 2 / 2 ^ 190 := by
  obtain ⟨hq1, hq2⟩ := rsq_inner (y := y) hr0 hr1 hr
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) hy
  have hu1 : (y : ℝ) * r / 2 ^ 190 ≤ 6 / 5 := by linarith only [(abs_le.mp hy).2, hb]
  have hu0 : 0 ≤ (y : ℝ) * r / 2 ^ 190 := by positivity
  have hu2 : ((y : ℝ) * r / 2 ^ 190) ^ 2 ≤ 36 / 25 := by nlinarith only [hu1, hu0]
  unfold arcRsqStep
  generalize wt * (y * y / aF) / aF = q at hq1 hq2 ⊢
  have hq3 : q ≤ 3 * 2 ^ 190 := by
    have : (q : ℝ) ≤ 3 * 2 ^ 190 := by nlinarith only [hq1, hu2]
    exact_mod_cast this
  have hc : ((3 * 2 ^ 190 - q : ℕ) : ℝ) = 3 * 2 ^ 190 - q := by
    rw [Nat.cast_sub hq3]; push_cast; ring
  have h1 : ((y * (3 * 2 ^ 190 - q) / 2 ^ 191 : ℕ) : ℝ) * (2 * 2 ^ 190) ≤
      (y : ℝ) * (3 * 2 ^ 190 - q) := by
    rw [← hc]
    have := Nat.div_mul_le_self (y * (3 * 2 ^ 190 - q)) (2 ^ 191)
    have e : (2 : ℝ) * 2 ^ 190 = 2 ^ 191 := by norm_num
    rw [e]; exact_mod_cast this
  have h2 : (y : ℝ) * (3 * 2 ^ 190 - q) <
      (((y * (3 * 2 ^ 190 - q) / 2 ^ 191 : ℕ) : ℝ) + 1) * (2 * 2 ^ 190) := by
    rw [← hc]
    have h : y * (3 * 2 ^ 190 - q) < (y * (3 * 2 ^ 190 - q) / 2 ^ 191 + 1) * 2 ^ 191 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
    have e : (2 : ℝ) * 2 ^ 190 = 2 ^ 191 := by norm_num
    rw [e]; exact_mod_cast h
  exact rsq_step_real (by positivity) hr0 hr1 hb hy hq1 hq2 h1 h2

/-- **Four Newton steps** from a seed within `1/950`: within `(13/16)·2^-145`. -/
theorem arcRsqStep_iter {wt y : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : r ^ 2 * 2 ^ 190 = wt) (hy : |(y : ℝ) * r / 2 ^ 190 - 1| ≤ 1 / 950) :
    |((arcRsqStep wt)^[4] y : ℝ) * r / 2 ^ 190 - 1| ≤ 13 / 16 / 2 ^ 145 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have s1 := (arcRsqStep_err hr0 hr1 hr (by norm_num) hy).trans
    (show 8 / 5 * (1 / 950 : ℝ) ^ 2 + 2 / 2 ^ 190 ≤ 1 / 2 ^ 19 by norm_num)
  have s2 := (arcRsqStep_err hr0 hr1 hr (by norm_num) s1).trans
    (show 8 / 5 * (1 / 2 ^ 19 : ℝ) ^ 2 + 2 / 2 ^ 190 ≤ 1 / 2 ^ 37 by norm_num)
  have s3 := (arcRsqStep_err hr0 hr1 hr (by norm_num) s2).trans
    (show 8 / 5 * (1 / 2 ^ 37 : ℝ) ^ 2 + 2 / 2 ^ 190 ≤ 1 / 2 ^ 73 by norm_num)
  exact (arcRsqStep_err hr0 hr1 hr (by norm_num) s3).trans
    (show 8 / 5 * (1 / 2 ^ 73 : ℝ) ^ 2 + 2 / 2 ^ 190 ≤ 13 / 16 / 2 ^ 145 by norm_num)

end Mathri.Atan
