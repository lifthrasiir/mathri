/-
The errors of the binary64 logarithm of a double-double (`Mathri.Asinh.F64.Kernel`), on real numbers.

* `lnAdd_real`: with the head `rh`, `A = l·LH` and `t` of the binary64 `log` within `43·2^-69·|ℓ|`
  of `ℓ` (`Mathri.Log.lnTail`), `m = RN(t + c)` and `d = RN(A + m)`, `rh + d` is within
  `|ℓ|/2^63 + 1.01·2^-52·|c| + 3E` of `ℓ + c`.
* `log1p_sq`: `|log(1 + ε) - ε| ≤ 2ε²` for `|ε| ≤ 1/2`.
* `lnDD_real`: with `c = RN(tl/th)`, a kernel within `1.14·2^-55·|ℓ| + 1.01·2^-52·|c|` of
  `ℓ + c` is within `1.14·2^-55·log th + |tl/th|/2^46 + 2^-999` of `log(th + tl)`, for
  `|tl| ≤ th/2^48`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- **The low part plus `c`**: `rh + RN(A + RN(t + c))` against `ℓ + c`. -/
theorem lnAdd_real {ℓ rh A t c m d E : ℝ} (hS : |rh + A + t - ℓ| ≤ 43 / 2 ^ 69 * |ℓ|)
    (hA : |A| ≤ 101 / 100 / 2 ^ 12 * |ℓ|) (ht : |t| ≤ 1 / 2 ^ 50 * |ℓ|)
    (hm : |m - (t + c)| ≤ 1 / 2 ^ 53 * |t + c| + E) (hd : |d - (A + m)| ≤ 1 / 2 ^ 53 * |A + m| + E)
    (hE : 0 ≤ E) :
    |rh + d - (ℓ + c)| ≤ |ℓ| / 2 ^ 63 + 101 / 100 / 2 ^ 52 * |c| + 3 * E := by
  have hl := abs_nonneg ℓ
  have hc := abs_nonneg c
  have htc := abs_add_le t c
  have bm : |m - (t + c)| ≤ 1 / 2 ^ 53 * (|t| + |c|) + E := by
    have := mul_le_mul_of_nonneg_left htc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hm, this]
  have bAm : |A + m| ≤ |A| + (|t| + |c|) + (1 / 2 ^ 53 * (|t| + |c|) + E) := by
    have k1 := abs_add_le A m
    have k2 : |m| ≤ |t + c| + |m - (t + c)| := by
      have := abs_add_le (t + c) (m - (t + c)); rwa [add_sub_cancel] at this
    linarith only [k1, k2, htc, bm]
  have bd : |d - (A + m)| ≤ 1 / 2 ^ 53 * (|A| + (|t| + |c|) + (1 / 2 ^ 53 * (|t| + |c|) + E)) + E := by
    have := mul_le_mul_of_nonneg_left bAm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hd, this]
  have e : rh + d - (ℓ + c) = (rh + A + t - ℓ) + (m - (t + c)) + (d - (A + m)) := by ring
  rw [e]
  have h3 := abs_add_three (rh + A + t - ℓ) (m - (t + c)) (d - (A + m))
  have hA0 := abs_nonneg A
  have ht0 := abs_nonneg t
  linarith only [h3, hS, bm, bd, hA, ht, hl, hc, hE, hA0, ht0]

/-- `log(1 + ε)` to first order. -/
private theorem log1p_sq {ε : ℝ} (h : |ε| ≤ 1 / 2) : |Real.log (1 + ε) - ε| ≤ 2 * ε ^ 2 := by
  have k := Real.abs_log_sub_add_sum_range_le (x := -ε) (by rw [abs_neg]; linarith only [h]) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at k
  norm_num at k
  have hε := abs_nonneg ε
  have h2 : ε ^ 2 / (1 - |ε|) ≤ 2 * ε ^ 2 := by
    rw [div_le_iff₀ (by linarith only [h])]
    have := sq_nonneg ε
    nlinarith only [this, h, hε]
  rw [show Real.log (1 + ε) - ε = -ε + Real.log (1 + ε) by ring]
  linarith only [k, h2]

/-- **The double-double**: `rh + d` against `log(th + tl)`, with `c = RN(tl/th)`. -/
theorem lnDD_real {th tl c ℓ v E F : ℝ} (h1 : 1 ≤ th) (htl : |tl| ≤ th / 2 ^ 48) (hℓ : ℓ = Real.log th)
    (hc : |c - tl / th| ≤ 1 / 2 ^ 53 * |tl / th| + E)
    (hv : |v - (ℓ + c)| ≤ |ℓ| * (57 / 50) / 2 ^ 55 + 101 / 100 / 2 ^ 52 * |c| + F)
    (hF : F ≤ 1 / 2 ^ 1000) (hE' : E ≤ 1 / 2 ^ 1002) :
    |v - Real.log (th + tl)| ≤
      Real.log th * (57 / 50) / 2 ^ 55 + |tl / th| / 2 ^ 46 + 1 / 2 ^ 999 := by
  have hth : 0 < th := by linarith only [h1]
  set ε := tl / th with hεd
  have hε : |ε| ≤ 1 / 2 ^ 48 := by
    rw [hεd, abs_div, abs_of_pos hth, div_le_iff₀ hth]; linarith only [htl]
  have e1 : th + tl = th * (1 + ε) := by rw [hεd]; field_simp
  have h1ε : 0 < 1 + ε := by
    have := abs_le.1 hε; linarith only [this.1]
  have e2 : Real.log (th + tl) = Real.log th + Real.log (1 + ε) := by
    rw [e1, Real.log_mul hth.ne' h1ε.ne']
  have k := log1p_sq (hε.trans (by norm_num))
  have hε0 := abs_nonneg ε
  have hsq : 2 * ε ^ 2 ≤ 2 / 2 ^ 48 * |ε| := by
    rw [← sq_abs]; nlinarith only [hε, hε0]
  have hl0 : 0 ≤ Real.log th := Real.log_nonneg h1
  rw [hℓ, abs_of_nonneg hl0] at hv
  have bc : |c| ≤ |ε| + (1 / 2 ^ 53 * |ε| + E) := by
    have := abs_add_le ε (c - ε); rw [add_sub_cancel] at this; linarith only [this, hc]
  have e3 : v - Real.log (th + tl) = (v - (Real.log th + c)) + (c - ε) - (Real.log (1 + ε) - ε) := by
    rw [e2]; ring
  rw [e3]
  have h3 := abs_sub ((v - (Real.log th + c)) + (c - ε)) (Real.log (1 + ε) - ε)
  have h4 := abs_add_le (v - (Real.log th + c)) (c - ε)
  have := mul_le_mul_of_nonneg_left bc (by norm_num : (0 : ℝ) ≤ 101 / 100 / 2 ^ 52)
  linarith only [h3, h4, hv, hc, k, hsq, this, hε0, hE', hF, hl0]

end Mathri.Asinh
