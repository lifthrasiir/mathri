/-
The error of the binary32 `pN` kernels of `log2f` and `logf` (`Mathri.Log2.F32.PnFn`) on real
numbers, with `u = 2^-24`, `f = z - 1 ∈ [-153/512, 103/256]`, `g = log(1 + f)/L`, `λ = log 2/L`
and `Y = k·λ + g`; `P` is the polynomial, `Ph` its value by Horner's scheme, within `2^-21`, and
`f·P` is within `ρ·|g|` of `g`.

* `lp32_zero_real`: `k = 0`, so `kc = 0` and the result is `RN(f·Ph)`;
* `lp32_k_real`: `k ≠ 0`, where `|Y| ≥ 0.4869·|k|·λ` and `|g| ≤ 1.054·|Y|`;

both within `(1.07ρ + 2^-20)·|Y|`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Mathri.Log2

/-- **`k = 0`**: `y = RN(f·Ph)`, `f ≠ 0`. -/
theorem lp32_zero_real {f P Ph g y ρ : ℝ} (hf : 1 / 2 ^ 24 ≤ |f|) (hg : 7 / 10 * |f| ≤ |g|)
    (hP : |Ph - P| ≤ 1 / 2 ^ 21) (happ : |f * P - g| ≤ ρ * |g|) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 10)
    (hy : |y - f * Ph| ≤ 1 / 2 ^ 24 * |f * Ph| + 1 / 2 ^ 150) :
    |y - g| ≤ (107 / 100 * ρ + 1 / 2 ^ 20) * |g| := by
  have hg0 : 0 ≤ |g| := abs_nonneg g
  have hf0 : 0 ≤ |f| := abs_nonneg f
  have e1 : |f * Ph - f * P| ≤ |f| / 2 ^ 21 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hP hf0
    linarith only [this]
  have hfg : |f| ≤ 10 / 7 * |g| := by linarith only [hg]
  have e2 : |f * Ph - g| ≤ ρ * |g| + 10 / 7 / 2 ^ 21 * |g| := by
    have := abs_sub_le (f * Ph) (f * P) g
    linarith only [this, e1, happ, hfg]
  have hρg : ρ * |g| ≤ 1 / 10 * |g| := mul_le_mul_of_nonneg_right hρ hg0
  have h3 : |f * Ph| ≤ 2 * |g| := by
    have := abs_sub_abs_le_abs_sub (f * Ph) g
    linarith only [this, e2, hρg, hg0]
  have hη : 1 / 2 ^ 150 ≤ 1 / 2 ^ 100 * |g| := by
    have : 7 / 10 / 2 ^ 24 ≤ |g| := by linarith only [hf, hg]
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100)
    linarith only [this]
  have := abs_sub_le y (f * Ph) g
  have h4 : 1 / 2 ^ 24 * |f * Ph| ≤ 2 / 2 ^ 24 * |g| := by linarith only [h3]
  have h5 : 0 ≤ ρ * |g| := mul_nonneg hρ0 hg0
  nlinarith only [this, hy, e2, h4, hη, h5, hg0]

/-- **`k ≠ 0`**: `y = RN(f·Ph + kc)`, with `kc` within `1.6u·|k|·λ + η` of `k·λ`. -/
theorem lp32_k_real {f P Ph g y ρ K Y kc kl lam : ℝ} (hK : lam ≤ K) (hlam : 69 / 100 ≤ lam)
    (hg : |g| ≤ 5131 / 10000 * lam) (hY : Y = kl + g) (hkl : |kl| = K)
    (hf : |f| ≤ 41 / 100)
    (hP : |Ph - P| ≤ 1 / 2 ^ 21) (happ : |f * P - g| ≤ ρ * |g|) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 10)
    (hkc : |kc - kl| ≤ 16 / 10 / 2 ^ 24 * K + 1 / 2 ^ 150)
    (hy : |y - (f * Ph + kc)| ≤ 1 / 2 ^ 24 * |f * Ph + kc| + 1 / 2 ^ 150) :
    |y - Y| ≤ (107 / 100 * ρ + 1 / 2 ^ 20) * |Y| := by
  have hg0 : 0 ≤ |g| := abs_nonneg g
  have hgK : |g| ≤ 5131 / 10000 * K := by linarith only [hg, hK]
  have hYK : 4869 / 10000 * K ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub kl (-g)
    rw [abs_neg, sub_neg_eq_add, ← hY, hkl] at this
    linarith only [this, hgK]
  have hY0 : 4869 / 10000 * (69 / 100) ≤ |Y| := by linarith only [hYK, hK, hlam]
  have hgY : |g| ≤ 10539 / 10000 * |Y| := by linarith only [hgK, hYK, abs_nonneg Y]
  -- the polynomial
  have e1 : |f * Ph - f * P| ≤ 41 / 100 / 2 ^ 21 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul hf hP (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hρg : ρ * |g| ≤ ρ * (10539 / 10000 * |Y|) := mul_le_mul_of_nonneg_left hgY hρ0
  have hv : |f * Ph + kc - Y| ≤ ρ * (10539 / 10000 * |Y|) + 41 / 100 / 2 ^ 21 +
      16 / 10 / 2 ^ 24 * K + 1 / 2 ^ 150 := by
    rw [show f * Ph + kc - Y = (f * Ph - f * P) + (f * P - g) + (kc - kl) by rw [hY]; ring]
    have := abs_add_le ((f * Ph - f * P) + (f * P - g)) (kc - kl)
    have := abs_add_le (f * Ph - f * P) (f * P - g)
    linarith only [this, abs_add_le ((f * Ph - f * P) + (f * P - g)) (kc - kl), e1, happ, hρg,
      hkc]
  -- in units of `|Y|`
  have hc1 : 41 / 100 / 2 ^ 21 ≤ 10 / 2 ^ 24 * |Y| := by linarith only [hY0]
  have hc2 : 16 / 10 / 2 ^ 24 * K ≤ 33 / 10 / 2 ^ 24 * |Y| := by linarith only [hYK, abs_nonneg Y]
  have hc3 : 1 / 2 ^ 150 ≤ 1 / 2 ^ 100 * |Y| := by linarith only [hY0]
  have hρY : ρ * (10539 / 10000 * |Y|) ≤ 1 / 10 * (10539 / 10000 * |Y|) :=
    mul_le_mul_of_nonneg_right hρ (by linarith only [hY0])
  have hv' : |f * Ph + kc| ≤ 2 * |Y| := by
    have := abs_sub_abs_le_abs_sub (f * Ph + kc) Y
    linarith only [this, hv, hc1, hc2, hc3, hρY]
  have := abs_sub_le y (f * Ph + kc) Y
  have h5 : 0 ≤ ρ * |Y| := mul_nonneg hρ0 (abs_nonneg Y)
  nlinarith only [this, hy, hv, hv', hc1, hc2, hc3, h5]

end Mathri.Log2
