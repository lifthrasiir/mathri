/-
`V = 2·A·(A + S) - P2` in the accurate path of the binary64 `acosh_cr` (`Mathri.Asinh.acCRV`), on
real numbers: with `a = A·c/2^188 ≥ 1` (`c = 2^ea`) and `S` within `2^-145` of `√(A² - P2)`,

* `acCRV_ident`: the exact `Vx = 2·A·(A + s) - p`, `s = √(A² - p)`, `p = 2^376/c²`, is `u·2^376/c²`,
  `u = (a + √(a² - 1))²`;
* `acCRV_delta1`: with `P2 = p`, `V - Vx = 2·A·(S - s)` is at most `2^-145·2·A·s`, and
  `Vx - p = 2·A·s + 2·s² = (1 - 1/u)·Vx`: `V/Vx - 1` is within `2^-145·(1 - 1/u)`, which stays
  relative to `u - 1` as `a → 1`;
* `acCRV_delta2`: with `P2 = 0` (`p ≤ 2^-2`), `V/Vx - 1` is within `2^-145`.
-/
module

public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `A·A·c² = a²·2^376`. -/
private theorem acCR_AAc {A a c : ℝ} (ha : a * 2 ^ 188 = A * c) : A * A * c ^ 2 = a ^ 2 * 2 ^ 376 := by
  rw [show A * A * c ^ 2 = (A * c) ^ 2 by ring, ← ha]; ring

/-- **The exact `V`**: `(2·A·(A + s) - p)·c²/2^376 = (a + √(a² - 1))²`. -/
theorem acCRV_ident {A a c : ℝ} (hc : 0 < c) (ha1 : 1 ≤ a) (ha : a * 2 ^ 188 = A * c) :
    (2 * A * (A + √(A * A - 2 ^ 376 / c ^ 2)) - 2 ^ 376 / c ^ 2) * c ^ 2 / 2 ^ 376 =
      (a + √(a ^ 2 - 1)) ^ 2 := by
  have hA : A = a * 2 ^ 188 / c := by field_simp; linarith only [ha]
  have hq0 : 0 ≤ a ^ 2 - 1 := by nlinarith only [ha1]
  have hr := Real.sq_sqrt hq0
  have hs : √(A * A - 2 ^ 376 / c ^ 2) = √(a ^ 2 - 1) * 2 ^ 188 / c := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √(a ^ 2 - 1) * 2 ^ 188 / c)]
    congr 1
    rw [div_pow, mul_pow, hr, hA]; field_simp
  rw [hs, hA]
  field_simp
  rw [show (a + √(a ^ 2 - 1)) ^ 2 = a ^ 2 + 2 * a * √(a ^ 2 - 1) + √(a ^ 2 - 1) ^ 2 by ring, hr]
  ring

/-- `V/Vx - 1` with `P2 = p`: within `2^-145·(1 - 1/u)`. -/
theorem acCRV_delta1 {A S P2 a c : ℝ} (hA : 0 < A) (hc : 0 < c) (ha1 : 1 ≤ a)
    (ha : a * 2 ^ 188 = A * c) (hP : P2 * c ^ 2 = 2 ^ 376)
    (hS : |S - √(A * A - P2)| ≤ √(A * A - P2) / 2 ^ 145) :
    |(2 * A * (A + S) - P2) / (2 * A * (A + √(A * A - P2)) - P2) - 1| ≤
      (1 - 1 / (a + √(a ^ 2 - 1)) ^ 2) / 2 ^ 145 := by
  have hp : P2 = 2 ^ 376 / c ^ 2 := by field_simp; linarith only [hP]
  have hW : P2 ≤ A * A := by
    have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha1]
    have k := mul_le_mul_of_nonneg_right ha2 (by positivity : (0 : ℝ) ≤ 2 ^ 376)
    have : P2 * c ^ 2 ≤ A * A * c ^ 2 := by rw [hP, acCR_AAc ha]; linarith only [k]
    exact le_of_mul_le_mul_right this (by positivity)
  set s := √(A * A - P2) with hsd
  have hs2 : s ^ 2 = A * A - P2 := Real.sq_sqrt (by linarith only [hW])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set Vx := 2 * A * (A + s) - P2 with hVx
  have hV0 : 0 < Vx := by
    have h1 : 0 ≤ 2 * A * s := by positivity
    have h2 : 0 < A * A := by positivity
    rw [hVx]; linarith only [h1, h2, hW]
  have hu : (a + √(a ^ 2 - 1)) ^ 2 = Vx * c ^ 2 / 2 ^ 376 := by
    rw [← acCRV_ident hc ha1 ha, hVx, hsd, hp]
  have hu' : 1 / (a + √(a ^ 2 - 1)) ^ 2 = P2 / Vx := by
    rw [hu, hp]; field_simp
  rw [hu']
  have e : (2 * A * (A + S) - P2) / Vx - 1 = 2 * A * (S - s) / Vx := by
    field_simp; rw [hVx]; ring
  rw [e, abs_div, abs_of_pos hV0, div_le_iff₀ hV0, abs_mul, abs_of_pos (by positivity : 0 < 2 * A)]
  have h1 : 2 * A * |S - s| ≤ 2 * A * (s / 2 ^ 145) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : (1 - P2 / Vx) / 2 ^ 145 * Vx = (Vx - P2) / 2 ^ 145 := by field_simp
  rw [h2]
  have h3 : 0 ≤ s ^ 2 := sq_nonneg s
  have h4 : 2 * A * (s / 2 ^ 145) = 2 * A * s / 2 ^ 145 := by ring
  have h5 : Vx - P2 = 2 * A * s + 2 * s ^ 2 := by rw [hVx, hs2]; ring
  rw [h5]
  have h6 : 2 * A * s / 2 ^ 145 ≤ (2 * A * s + 2 * s ^ 2) / 2 ^ 145 :=
    div_le_div_of_nonneg_right (by linarith only [h3]) (by positivity)
  linarith only [h1, h4, h6]

/-- `V/Vx - 1` with `P2 = 0` and `c² ≥ 2^378`: within `2^-145`. -/
theorem acCRV_delta2 {A S c : ℝ} (hA : 2 ^ 162 ≤ A) (hc : 2 ^ 378 ≤ c ^ 2)
    (hS : |S - √(A * A - 0)| ≤ √(A * A - 0) / 2 ^ 145) :
    |(2 * A * (A + S) - 0) / (2 * A * (A + √(A * A - 2 ^ 376 / c ^ 2)) - 2 ^ 376 / c ^ 2) - 1| ≤
      1 / 2 ^ 145 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA
  rw [sub_zero, Real.sqrt_mul_self hA0.le] at hS
  set p : ℝ := 2 ^ 376 / c ^ 2 with hpd
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 / 4 := by
    rw [hpd, div_le_iff₀ (lt_of_lt_of_le (by positivity) hc)]
    have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have e : (1 : ℝ) / 4 * 2 ^ 378 = 2 ^ 376 := by norm_num
    linarith only [this, e]
  have hAA : (2 : ℝ) ^ 324 ≤ A * A := by
    have := mul_le_mul hA hA (by positivity) hA0.le; norm_num at this ⊢; linarith only [this]
  set s := √(A * A - p) with hsd
  have hs1 : s ≤ A := by
    rw [hsd, Real.sqrt_le_left hA0.le]; nlinarith only [hp0]
  have ht0 : 0 ≤ p / A := by positivity
  have ht1 : p / A ≤ p := div_le_self hp0 hA1
  have hs2 : A - p / A ≤ s := by
    rw [hsd]; refine Real.le_sqrt_of_sq_le ?_
    have e : (A - p / A) ^ 2 = A * A - p - p + (p / A) ^ 2 := by field_simp; ring
    rw [e]; nlinarith only [ht0, ht1, hp1]
  have hAs : 2 * A * (A - s) ≤ 2 * p := by
    have k : 2 * A * (p / A) = 2 * p := by field_simp
    have := mul_le_mul_of_nonneg_left (show A - s ≤ p / A by linarith only [hs2])
      (by positivity : (0 : ℝ) ≤ 2 * A)
    linarith only [this, k]
  have hAs0 : 0 ≤ 2 * A * (A - s) := mul_nonneg (by positivity) (by linarith only [hs1])
  set Vx := 2 * A * (A + s) - p with hVx
  have hVx4 : 4 * (A * A) - 3 * p ≤ Vx := by rw [hVx]; linarith only [hAs]
  have hV0 : 0 < Vx := by linarith only [hVx4, hAA, hp1]
  have e : (2 * A * (A + S) - 0) / Vx - 1 = (2 * A * (S - A) + 2 * A * (A - s) + p) / Vx := by
    field_simp; rw [hVx]; ring
  rw [e, abs_div, abs_of_pos hV0, div_le_iff₀ hV0]
  have h1 : |2 * A * (S - A)| ≤ 2 * A * (A / 2 ^ 145) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * A)]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h3 := abs_add_le (2 * A * (S - A)) (2 * A * (A - s) + p)
  rw [← add_assoc] at h3
  have h4 : |2 * A * (A - s) + p| ≤ 3 * p := by
    rw [abs_of_nonneg (by linarith only [hAs0, hp0])]; linarith only [hAs]
  have h5 : 2 * A * (A / 2 ^ 145) = 2 * (A * A) / 2 ^ 145 := by ring
  have h6 : 1 / 2 ^ 145 * (4 * (A * A) - 3 * p) ≤ 1 / 2 ^ 145 * Vx :=
    mul_le_mul_of_nonneg_left hVx4 (by positivity)
  have h7 : 3 * p + 3 * p / 2 ^ 145 ≤ 2 * (A * A) / 2 ^ 145 := by
    have : (1 : ℝ) ≤ 2 * (A * A) / 2 ^ 145 := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hAA, (by norm_num : (2 : ℝ) ^ 145 ≤ 2 * 2 ^ 324)]
    have : 3 * p / 2 ^ 145 ≤ 3 * p := div_le_self (by linarith only [hp0]) (by norm_num)
    linarith only [this, hp1, ‹(1 : ℝ) ≤ _›]
  have h8 : 1 / 2 ^ 145 * (4 * (A * A) - 3 * p) = 4 * (A * A) / 2 ^ 145 - 3 * p / 2 ^ 145 := by ring
  linarith only [h1, h3, h4, h5, h6, h7, h8]

end Mathri.Asinh
