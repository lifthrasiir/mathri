/-
The last product of the arctangent of the binary64 `atan`/`asin`/`acos` accurate path, on real
numbers: `m = r·h/F` within `2^-140·arctan(ρ)·F + 7` of `arctan(ρ)·F`.
-/
module

public import Mathri.Atan.F64.CR.AccThetaJ

@[expose] public section

namespace Mathri.Atan

/-- `r ≤ F/99`, hence `u = r²/F ≤ F/8192`. -/
theorem theta_r_le {F ρ r : ℝ} (hF : 2 ^ 150 ≤ F) (hρ1 : ρ < 1 / 100)
    (hr : |r - ρ * F| ≤ ρ * (F / 10 ^ 43 + 5) + 1) : r ≤ F / 99 := by
  have h1 : ρ * F ≤ 1 / 100 * F := mul_le_mul_of_nonneg_right hρ1.le (by linarith only [hF])
  have h2 := (abs_le.mp hr).2
  linarith only [h1, h2, hF, hρ1]

/-- The error of `r` (`E`) and of `v = u/F`. -/
private theorem theta_v {F ρ r u : ℝ} (hF : 2 ^ 150 ≤ F) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 100)
    (hr0 : 0 ≤ r) (hr : |r - ρ * F| ≤ ρ * (F / 10 ^ 43 + 5) + 1)
    (hu1 : u * F ≤ r * r) (hu2 : r * r < u * F + F) :
    |r - ρ * F| ≤ ρ * F / 10 ^ 43 + 21 / 20 ∧ ρ * F / 10 ^ 43 + 21 / 20 ≤ F / 10 ^ 40 ∧
      |u / F - ρ ^ 2| ≤ (ρ * F / 10 ^ 43 + 21 / 20) / F * (3 / 100) + 1 / F := by
  have hFp : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have hρF : ρ * F ≤ 1 / 100 * F := mul_le_mul_of_nonneg_right hρ1.le hFp.le
  have hr99 := theta_r_le hF hρ1 hr
  -- `E`: the error of `r`
  have hE : |r - ρ * F| ≤ ρ * F / 10 ^ 43 + 21 / 20 := by
    have := abs_le.mp hr; rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, hρ1, hρ0]
  generalize hEd : ρ * F / 10 ^ 43 + 21 / 20 = E at hE ⊢
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hE
  have hE1 : E ≤ F / 10 ^ 40 := by
    have : (21 : ℝ) / 20 ≤ F / 10 ^ 41 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hF]
    linarith only [hEd, hρF, this]
  -- `a = r/F`, `v = u/F`
  have ha : |r / F - ρ| ≤ E / F := by
    rw [show r / F - ρ = (r - ρ * F) / F by field_simp, abs_div, abs_of_pos hFp]
    exact div_le_div_of_nonneg_right hE hFp.le
  have ha1 : r / F ≤ 1 / 99 := by rw [div_le_iff₀ hFp]; linarith only [hr99]
  have ha0 : 0 ≤ r / F := div_nonneg hr0 hFp.le
  have hF2 : 0 < F ^ 2 := by positivity
  have hv1 : u / F ≤ (r / F) ^ 2 := by
    have e : u / F - (r / F) ^ 2 = (u * F - r * r) / F ^ 2 := by field_simp
    have : (u * F - r * r) / F ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hu1]) hF2.le
    linarith only [e, this]
  have hv2 : (r / F) ^ 2 - 1 / F < u / F := by
    have e : (r / F) ^ 2 - 1 / F - u / F = (r * r - u * F - F) / F ^ 2 := by field_simp; ring
    have : (r * r - u * F - F) / F ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith only [hu2]) hF2
    linarith only [e, this]
  have hsq : |(r / F) ^ 2 - ρ ^ 2| ≤ E / F * (3 / 100) := by
    rw [show (r / F) ^ 2 - ρ ^ 2 = (r / F - ρ) * (r / F + ρ) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha0 hρ0)]
    exact mul_le_mul ha (by linarith only [ha1, hρ1]) (by positivity) (by positivity)
  have hv : |u / F - ρ ^ 2| ≤ E / F * (3 / 100) + 1 / F := by
    have := abs_le.mp hsq
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hv1, hv2]
  exact ⟨hE, hE1, hv⟩

/-- The error of the final product on real numbers: `a = r/F`, `v = u/F`, `s = S(v)`,
`s0 = S(ρ²)`, `A = arctan ρ`. -/
theorem theta_real {F ρ r u h m A s s0 : ℝ} (hF : 2 ^ 150 ≤ F) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 100)
    (hr0 : 0 ≤ r) (hr : |r - ρ * F| ≤ ρ * (F / 10 ^ 43 + 5) + 1)
    (hu1 : u * F ≤ r * r) (hu2 : r * r < u * F + F) (hh : |h - F * s| ≤ 2)
    (hm1 : m * F ≤ r * h) (hm2 : r * h < m * F + F) (hA : |A - ρ * s0| ≤ 2 * ρ ^ 23)
    (hs : |s - s0| ≤ |u / F - ρ ^ 2|) (hs0 : |s0 - 1| ≤ ρ ^ 2) :
    |m - A * F| ≤ A * F / 2 ^ 140 + 7 := by
  have hFp : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have hρF : ρ * F ≤ 1 / 100 * F := mul_le_mul_of_nonneg_right hρ1.le hFp.le
  have hr99 := theta_r_le hF hρ1 hr
  obtain ⟨hE, hE1, hv⟩ := theta_v hF hρ0 hρ1 hr0 hr hu1 hu2
  generalize hEd : ρ * F / 10 ^ 43 + 21 / 20 = E at hE hE1 hv
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hE
  have ha1 : r / F ≤ 1 / 99 := by rw [div_le_iff₀ hFp]; linarith only [hr99]
  have ha0 : 0 ≤ r / F := div_nonneg hr0 hFp.le
  have hs' := le_trans hs hv
  have hεF : E / F ≤ 1 / 10 ^ 40 := by rw [div_le_iff₀ hFp]; linarith only [hE1]
  have hwF : 1 / F ≤ 1 / 2 ^ 150 := one_div_le_one_div_of_le (by norm_num) hF
  have hρ2 : ρ ^ 2 ≤ 1 / 10000 := by nlinarith only [hρ0, hρ1]
  have hsb := abs_le.mp hs'
  have hs0b := abs_le.mp hs0
  have hs1 : s ≤ 101 / 100 := by linarith only [hsb.2, hs0b.2, hρ2, hεF, hwF]
  have hs2 : 0 ≤ s := by linarith only [hsb.1, hs0b.1, hρ2, hεF, hwF]
  -- the pieces
  have p5 : |r * h / F - r * s| ≤ 2 / 99 := by
    rw [show r * h / F - r * s = r / F * (h - F * s) by field_simp, abs_mul, abs_of_nonneg ha0]
    calc r / F * |h - F * s| ≤ 1 / 99 * 2 := mul_le_mul ha1 hh (abs_nonneg _) (by norm_num)
      _ = 2 / 99 := by norm_num
  have p6 : |r * s - ρ * F * s| ≤ E * (101 / 100) := by
    rw [show r * s - ρ * F * s = (r - ρ * F) * s by ring, abs_mul, abs_of_nonneg hs2]
    exact mul_le_mul hE hs1 hs2 hE0
  have p7 : |ρ * F * s - ρ * F * s0| ≤ 1 / 100 * (E * (3 / 100) + 1) := by
    rw [show ρ * F * s - ρ * F * s0 = ρ * F * (s - s0) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    have e : ρ * F * (E / F * (3 / 100) + 1 / F) = ρ * (E * (3 / 100) + 1) := by field_simp
    calc ρ * F * |s - s0| ≤ ρ * F * (E / F * (3 / 100) + 1 / F) :=
          mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = ρ * (E * (3 / 100) + 1) := e
      _ ≤ 1 / 100 * (E * (3 / 100) + 1) :=
          mul_le_mul_of_nonneg_right hρ1.le (by positivity)
  have p8 : |ρ * F * s0 - A * F| ≤ 2 * ρ ^ 23 * F := by
    rw [show ρ * F * s0 - A * F = -((A - ρ * s0) * F) by ring, abs_neg, abs_mul,
      abs_of_pos hFp]
    exact mul_le_mul_of_nonneg_right hA hFp.le
  have p9 : |m - r * h / F| ≤ 1 := by
    have h1 : m ≤ r * h / F := by rw [le_div_iff₀ hFp]; exact hm1
    have h2 : r * h / F < m + 1 := by rw [div_lt_iff₀ hFp]; linarith only [hm2]
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  -- `ρ^23 ≤ ρ/10^44` and `A ≥ (999/1000)·ρ`
  have h22 : ρ ^ 22 ≤ (1 / 100) ^ 22 := pow_le_pow_left₀ hρ0 hρ1.le 22
  have h23 : ρ ^ 23 * F ≤ ρ * F / 10 ^ 44 := by
    rw [show ρ ^ 23 * F = ρ * F * ρ ^ 22 by ring, mul_div_assoc]
    have h22b : ρ ^ 22 ≤ 1 / 10 ^ 44 := le_trans h22 (by norm_num)
    calc ρ * F * ρ ^ 22 ≤ ρ * F * (1 / 10 ^ 44) :=
          mul_le_mul_of_nonneg_left h22b (mul_nonneg hρ0 hFp.le)
      _ = ρ * (F / 10 ^ 44) := by ring
  have hAl : 999 / 1000 * ρ ≤ A := by
    have h3 : ρ * ρ ^ 2 ≤ ρ * (1 / 10000) := mul_le_mul_of_nonneg_left hρ2 hρ0
    have h4 : ρ * s0 ≥ ρ * (1 - ρ ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hs0b.1]) hρ0
    have h5 : ρ ^ 23 ≤ ρ * (1 / 100) ^ 22 := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left h22 hρ0
    have := abs_le.mp hA
    nlinarith only [h3, h4, h5, this.1, hρ0]
  have hAF : 999 / 1000 * (ρ * F) ≤ A * F := by
    have := mul_le_mul_of_nonneg_right hAl hFp.le; linarith only [this]
  have q5 := abs_le.mp p5
  have q6 := abs_le.mp p6
  have q7 := abs_le.mp p7
  have q8 := abs_le.mp p8
  have q9 := abs_le.mp p9
  rw [abs_le]
  constructor <;> linarith only [q5.1, q5.2, q6.1, q6.2, q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, h23,
    hAF, hEd, hE0]

end Mathri.Atan
