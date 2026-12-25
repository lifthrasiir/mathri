/-
Facts about `artanh` behind the binary64 `atanh` (`Mathri.Asinh.F64.AtanhFn`), on real numbers:

* `atanh_tiny_real`: `|a - artanh a| ≤ artanh a/2^53` for `0 ≤ a ≤ 2^-26`
  (`artanh a = a + a³/3 + O(a⁴)`);
* `log_atanhT_ge`: `log((1 + a)/(1 - a)) ≥ a`;
* `atanh_mid_real`: `v` near `log(q + ql)`, `q + ql` near `t = (1 + a)/(1 - a)`, is within
  `log t/2^54` of `log t = 2·artanh a`, for `a ≥ 2^-26`.
-/
module

public import Mathri.Asinh.F64.Core
import Mathri.Asinh.Spec

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `artanh a = log((1 + a)/(1 - a))/2`, for `0 ≤ a < 1`. -/
theorem artanh_half {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    Real.artanh a = Real.log ((1 + a) / (1 - a)) / 2 := by
  rw [Real.artanh_eq_half_log ⟨by linarith only [h0], h1.le⟩]; ring

/-- **Tiny inputs**: `a` is within `artanh a/2^53` of `artanh a`. -/
theorem atanh_tiny_real {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2 ^ 26) :
    |v - Real.artanh v| ≤ |Real.artanh v| / 2 ^ 53 := by
  have hv : |v| < 1 := by rw [abs_of_nonneg hv0]; linarith only [hv1]
  have k1 := Real.abs_log_sub_add_sum_range_le hv 3
  have k2 := Real.abs_log_sub_add_sum_range_le (x := -v) (by rwa [abs_neg]) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at k1 k2
  norm_num at k1 k2
  rw [abs_of_nonneg hv0] at k1 k2
  have hd : v ^ 4 / (1 - v) ≤ 2 * v ^ 4 := by
    rw [div_le_iff₀ (by linarith only [hv1])]
    have := pow_nonneg hv0 4
    nlinarith only [this, hv1, hv0]
  have h2 : v ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ hv0 hv1 2; rw [div_pow, ← pow_mul] at this; norm_num at this ⊢
    exact this
  have h3 : v ^ 3 ≤ v / 2 ^ 52 := by
    rw [show v ^ 3 = v * v ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left h2 hv0; linarith only [this]
  have h30 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
  have h4 : v ^ 4 ≤ v / 2 ^ 78 := by
    rw [show v ^ 4 = v * v ^ 3 by ring]
    have := mul_le_mul_of_nonneg_left h3 hv0
    have h5 : v * (v / 2 ^ 52) ≤ v / 2 ^ 78 := by
      rw [show v * (v / 2 ^ 52) = v * v / 2 ^ 52 by ring,
        div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [hv0, hv1]
    linarith only [this, h5]
  have h43 : v ^ 4 ≤ v ^ 3 / 2 ^ 26 := by
    rw [show v ^ 4 = v ^ 3 * v by ring]
    have := mul_le_mul_of_nonneg_left hv1 h30; linarith only [this]
  have hL := artanh_half hv0 (by linarith only [hv1])
  rw [Real.log_div (by linarith only [hv0]) (by linarith only [hv1])] at hL
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨b1, b2⟩ := abs_le.1 k2
  have l1 : v - Real.artanh v ≤ 0 := by rw [hL]; linarith only [a1, a2, b1, b2, hd, h43, h30]
  have l2 : Real.artanh v - v ≤ v / 2 ^ 52 / 3 + 2 * (v / 2 ^ 78) := by
    rw [hL]; linarith only [a1, a2, b1, b2, hd, h4, h30, h3]
  have hA0 : 0 ≤ Real.artanh v := Real.artanh_nonneg hv0
  rw [abs_of_nonpos l1, abs_of_nonneg hA0]
  linarith only [l2, hv0, l1]

/-- **Tiny inputs**, of either sign. -/
theorem atanh_tiny_abs {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 26) :
    |x - Real.artanh x| ≤ |Real.artanh x| / 2 ^ 53 := by
  rcases le_total 0 x with h0 | h0
  · exact atanh_tiny_real h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := atanh_tiny_real (v := -x) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hx)
    rwa [artanh_odd, abs_neg, show -x - -Real.artanh x = -(x - Real.artanh x) by ring,
      abs_neg] at this

/-- `log((1 + a)/(1 - a)) ≥ a`, for `0 ≤ a < 1`. -/
theorem log_atanhT_ge {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : a ≤ Real.log ((1 + a) / (1 - a)) := by
  have hT : 0 < (1 + a) / (1 - a) := div_pos (by linarith only [h0]) (by linarith only [h1])
  have k := Real.one_sub_inv_le_log_of_pos hT
  rw [inv_div] at k
  have e : 1 - (1 - a) / (1 + a) = 2 * a / (1 + a) := by
    field_simp; ring
  have : a ≤ 2 * a / (1 + a) := by
    rw [le_div_iff₀ (by linarith only [h0])]; nlinarith only [h0, h1]
  linarith only [k, e, this]

/-- **The main branch**: `log(q + ql)` for `q + ql ≈ t = (1 + a)/(1 - a)`, `a ≥ 2^-26`. -/
theorem atanh_mid_real {T Q QL v : ℝ} (hT1 : 1 ≤ T) (hTL : 1 / 2 ^ 26 ≤ Real.log T)
    (hQ1 : 1 ≤ Q) (hQL : |QL| ≤ Q / 2 ^ 48) (ht : |Q + QL - T| ≤ T / 2 ^ 98)
    (hv : |v - Real.log (Q + QL)| ≤
      Real.log Q * (57 / 50) / 2 ^ 55 + |QL / Q| / 2 ^ 46 + 1 / 2 ^ 999) :
    |v - Real.log T| ≤ Real.log T / 2 ^ 54 := by
  set X := Q + QL with hXd
  obtain ⟨x1, x2⟩ := abs_le.1 ht
  have hX : 0 < X := by linarith only [x1, hT1]
  have kX : |Real.log X - Real.log T| ≤ 1 / 2 ^ 97 := by
    refine abs_log_sub_le' hX (by linarith only [hT1]) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      linarith only [x1, x2, hT1]
  have hQ0 : 0 < Q := by linarith only [hQ1]
  obtain ⟨l1, l2⟩ := abs_le.1 hQL
  have hε : |QL / Q| ≤ 1 / 2 ^ 48 := by
    rw [abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]; linarith only [hQL]
  have kQ : Real.log Q - Real.log X ≤ 1 / 2 ^ 47 := by
    have k := Real.log_le_sub_one_of_pos (div_pos hQ0 hX)
    rw [Real.log_div hQ0.ne' hX.ne'] at k
    have : Q / X - 1 ≤ 1 / 2 ^ 47 := by
      rw [div_sub_one hX.ne', div_le_iff₀ hX]; linarith only [l1, hX, hQ1]
    linarith only [k, this]
  have hl0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  obtain ⟨k1, k2⟩ := abs_le.1 kX
  have hlQ : Real.log Q ≤ (1 + 1 / 2 ^ 19) * Real.log T := by linarith only [kQ, k2, hTL]
  have := abs_add_le (v - Real.log X) (Real.log X - Real.log T)
  rw [sub_add_sub_cancel] at this
  linarith only [this, hv, kX, hε, hlQ, hTL]

end Mathri.Asinh
