/-
The last product of the arctangent of the binary64 `atan2` accurate path, on real numbers: with
`s = 2^d`, `ρ' = s·ρ ≤ 2`, `m = r·h/F` within `2^-237·arctan(ρ)·s·F + 29` of `arctan(ρ)·s·F`
(`b_theta_real`). As `Mathri.Atan.theta_real`, with the scale `s` that keeps the error relative
for small quotients.
-/
module

public import Mathri.Atan2.F64.CR.AccSer

@[expose] public section

namespace Mathri.Atan2

set_option exponentiation.threshold 2000

/-- The error of `a = r/F` against `ρ' = s·ρ`, and of `v = u/F` against `ρ²`. -/
private theorem b_theta_v {F s ρ r u : ℝ} (hF : 2 ^ 250 ≤ F) (hs : 1 ≤ s) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 100)
    (hρs : s * ρ ≤ 2) (hr0 : 0 ≤ r) (hr : |r - s * ρ * F| ≤ s * ρ * 9 + 1)
    (hu1 : u * (F * s ^ 2) ≤ r * r) (hu2 : r * r < u * (F * s ^ 2) + F * s ^ 2) :
    |r - s * ρ * F| ≤ 19 ∧ |u / F - ρ ^ 2| ≤ 2 / F := by
  have hFp : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have hsp : 0 < s := lt_of_lt_of_le one_pos hs
  have hE : |r - s * ρ * F| ≤ 19 := by linarith only [hr, hρs]
  refine ⟨hE, ?_⟩
  -- `b = r/(s·F)` against `ρ`
  have hsF : 0 < s * F := mul_pos hsp hFp
  have hb : |r / (s * F) - ρ| ≤ 19 / F := by
    rw [show r / (s * F) - ρ = (r - s * ρ * F) / (s * F) by field_simp, abs_div,
      abs_of_pos hsF, div_le_div_iff₀ hsF hFp]
    have : 19 * F ≤ 19 * (s * F) := by nlinarith only [hs, hFp]
    nlinarith only [hE, hFp, this]
  have hb0 : 0 ≤ r / (s * F) := div_nonneg hr0 hsF.le
  have h19 : 19 / F ≤ 1 / 2 ^ 245 := by
    rw [div_le_div_iff₀ hFp (by norm_num)]; linarith only [hF]
  have hb1 : r / (s * F) ≤ 1 / 50 := by
    have := (abs_le.1 hb).2; linarith only [this, hρ1, h19]
  have hsq : |(r / (s * F)) ^ 2 - ρ ^ 2| ≤ 19 / F * (1 / 25) := by
    rw [show (r / (s * F)) ^ 2 - ρ ^ 2 = (r / (s * F) - ρ) * (r / (s * F) + ρ) by ring, abs_mul,
      abs_of_nonneg (add_nonneg hb0 hρ0)]
    exact mul_le_mul hb (by linarith only [hb1, hρ1]) (by positivity) (by positivity)
  -- `v` against `b²`
  have hFs : 0 < F * s ^ 2 := by positivity
  have he : (r / (s * F)) ^ 2 = r * r / (F * s ^ 2) / F := by field_simp
  have hv1 : u / F ≤ (r / (s * F)) ^ 2 := by
    rw [he]
    apply div_le_div_of_nonneg_right _ hFp.le
    rw [le_div_iff₀ hFs]; exact hu1
  have hv2 : (r / (s * F)) ^ 2 - 1 / F < u / F := by
    rw [he, div_sub_div_same, div_lt_div_iff_of_pos_right hFp, sub_lt_iff_lt_add,
      div_lt_iff₀ hFs]
    linarith only [hu2]
  have hq := abs_le.1 hsq
  have h1F : 0 ≤ 1 / F := by positivity
  rw [abs_le]
  constructor
  · have : 19 / F * (1 / 25) ≤ 1 / F := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hFp]; nlinarith only [hFp]
    have e2 : 2 / F = 1 / F + 1 / F := by ring
    linarith only [hv2, hq.1, this, e2]
  · have e2 : 2 / F = 1 / F + 1 / F := by ring
    have : 19 / F * (1 / 25) ≤ 1 / F := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hFp]; nlinarith only [hFp]
    linarith only [hv1, hq.2, this, e2, h1F]

/-- **The error of the final product**: `a = arctan ρ`, `s0 = S(ρ²)`, `S = S(u/F)`. -/
theorem b_theta_real {F s ρ r u h m A S s0 : ℝ} (hF : 2 ^ 250 ≤ F) (hs : 1 ≤ s) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1 / 100) (hρs : s * ρ ≤ 2) (hr0 : 0 ≤ r) (hr : |r - s * ρ * F| ≤ s * ρ * 9 + 1)
    (hu1 : u * (F * s ^ 2) ≤ r * r) (hu2 : r * r < u * (F * s ^ 2) + F * s ^ 2)
    (hh : |h - F * S| ≤ 2) (hm1 : m * F ≤ r * h) (hm2 : r * h < m * F + F)
    (hA : |A - ρ * s0| ≤ 2 * ρ ^ 37) (hS : |S - s0| ≤ |u / F - ρ ^ 2|) (hs0 : |s0 - 1| ≤ ρ ^ 2) :
    |m - A * s * F| ≤ A * s * F / 2 ^ 237 + 29 := by
  have hFp : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have hsp : 0 < s := lt_of_lt_of_le one_pos hs
  obtain ⟨hE, hv⟩ := b_theta_v hF hs hρ0 hρ1 hρs hr0 hr hu1 hu2
  have hS' := le_trans hS hv
  have h2F : 2 / F ≤ 1 / 2 ^ 249 := by
    rw [div_le_div_iff₀ hFp (by norm_num)]; linarith only [hF]
  have hρ2 : ρ ^ 2 ≤ 1 / 10000 := by nlinarith only [hρ0, hρ1]
  have hSb := abs_le.1 hS'
  have hs0b := abs_le.1 hs0
  have hhb := abs_le.1 hh
  -- `h/F ≤ 1.001`
  have hhF : h ≤ F * (1001 / 1000) := by
    have : F * S ≤ F * (1 + 1 / 10000 + 1 / 2 ^ 249) :=
      mul_le_mul_of_nonneg_left (by linarith only [hSb.2, hs0b.2, hρ2, h2F]) hFp.le
    have h2 : (2 : ℝ) ≤ F / 10000 := by rw [le_div_iff₀ (by norm_num)]; linarith only [hF]
    nlinarith only [this, hhb.2, h2, hFp]
  have hh0 : 0 ≤ h := by
    have : F * (1 - 1 / 10000 - 1 / 2 ^ 249) ≤ F * S :=
      mul_le_mul_of_nonneg_left (by linarith only [hSb.1, hs0b.1, hρ2, h2F]) hFp.le
    have h2 : (2 : ℝ) ≤ F / 10000 := by rw [le_div_iff₀ (by norm_num)]; linarith only [hF]
    nlinarith only [this, hhb.1, h2, hFp]
  -- `|h - F·s0| ≤ 4`
  have hhs0 : |h - F * s0| ≤ 4 := by
    have : |F * S - F * s0| ≤ 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hFp]
      calc F * |S - s0| ≤ F * (2 / F) := mul_le_mul_of_nonneg_left hS' hFp.le
        _ = 2 := by field_simp
    have := abs_sub_le h (F * S) (F * s0)
    linarith only [this, hh, ‹|F * S - F * s0| ≤ 2›]
  -- the pieces
  have p1 : |m - r * h / F| ≤ 1 := by
    have h1 : m ≤ r * h / F := by rw [le_div_iff₀ hFp]; exact hm1
    have h2 : r * h / F < m + 1 := by rw [div_lt_iff₀ hFp]; linarith only [hm2]
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have p2 : |r * h / F - s * ρ * F * (h / F)| ≤ 19 * (1001 / 1000) := by
    rw [show r * h / F - s * ρ * F * (h / F) = (r - s * ρ * F) * (h / F) by field_simp,
      abs_mul, abs_of_nonneg (div_nonneg hh0 hFp.le)]
    exact mul_le_mul hE (by rw [div_le_iff₀ hFp]; linarith only [hhF]) (by positivity)
      (by norm_num)
  have p3 : |s * ρ * F * (h / F) - s * ρ * F * s0| ≤ 8 := by
    rw [show s * ρ * F * (h / F) - s * ρ * F * s0 = s * ρ * (h - F * s0) by field_simp,
      abs_mul, abs_of_nonneg (by positivity)]
    calc s * ρ * |h - F * s0| ≤ 2 * 4 := mul_le_mul hρs hhs0 (abs_nonneg _) (by norm_num)
      _ = 8 := by norm_num
  have p4 : |s * ρ * F * s0 - A * s * F| ≤ 2 * ρ ^ 37 * (s * F) := by
    rw [show s * ρ * F * s0 - A * s * F = -((A - ρ * s0) * (s * F)) by ring, abs_neg, abs_mul,
      abs_of_pos (mul_pos hsp hFp)]
    exact mul_le_mul_of_nonneg_right hA (mul_pos hsp hFp).le
  -- `2ρ^37 ≤ A/2^237`
  have h36 : ρ ^ 36 ≤ (1 / 100) ^ 36 := pow_le_pow_left₀ hρ0 hρ1.le 36
  have hAl : 999 / 1000 * ρ ≤ A := by
    have h3 : ρ * ρ ^ 2 ≤ ρ * (1 / 10000) := mul_le_mul_of_nonneg_left hρ2 hρ0
    have h4 : ρ * (1 - ρ ^ 2) ≤ ρ * s0 := mul_le_mul_of_nonneg_left (by linarith only [hs0b.1]) hρ0
    have h5 : ρ ^ 37 ≤ ρ * (1 / 100) ^ 36 := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left h36 hρ0
    have := abs_le.mp hA
    nlinarith only [h3, h4, h5, this.1, hρ0]
  have hrA : 2 * ρ ^ 37 ≤ A / 2 ^ 237 := by
    have h5 : ρ ^ 37 ≤ ρ * (1 / 100) ^ 36 := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left h36 hρ0
    have : 2 * (ρ * (1 / 100) ^ 36) ≤ 999 / 1000 * ρ / 2 ^ 237 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith only [hρ0]
    have h6 : 999 / 1000 * ρ / 2 ^ 237 ≤ A / 2 ^ 237 :=
      div_le_div_of_nonneg_right hAl (by norm_num)
    linarith only [h5, this, h6]
  have p4' : 2 * ρ ^ 37 * (s * F) ≤ A * s * F / 2 ^ 237 := by
    have := mul_le_mul_of_nonneg_right hrA (mul_pos hsp hFp).le
    rw [show A * s * F / 2 ^ 237 = A / 2 ^ 237 * (s * F) by ring]; exact this
  have q1 := abs_le.mp p1
  have q2 := abs_le.mp p2
  have q3 := abs_le.mp p3
  have q4 := abs_le.mp p4
  rw [abs_le]
  constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, p4']

end Mathri.Atan2
