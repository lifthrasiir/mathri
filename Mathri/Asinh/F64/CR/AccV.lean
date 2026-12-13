/-
`V = 2·A·(A + S) + P2` in the accurate path of the binary64 `asinh_cr` (`Mathri.Asinh.asV`), on
real numbers: with `a = A·c/2^188` (`c = 2^ea`) and `S` within `2^-145` of `√(A² + P2)`,

* `asV_ident`: the exact `Vx = 2·A·(A + s) + p`, `s = √(A² + p)`, `p = 2^376/c²`, is `u·2^376/c²`,
  `u = (a + √(1 + a²))²`;
* `asV_log`: `log2 (V/2^376) + log2 c²` is within `2^-144·log2 u` of `log2 u`. With `P2 = p`, `V - Vx`
  is `2·A·(S - s)`, at most `2^-145·(Vx - p) = 2^-145·(1 - 1/u)·Vx`, and `log u ≥ 1 - 1/u`; with
  `P2 = 0` (`p ≤ 2^-2`, `u ≥ 4`), `V/Vx - 1` is within `2^-145`;
* `asV_range`: `2^376 + 2^350 ≤ V < 2^381`.
-/
module

public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The exact `V`**: `(2·A·(A + s) + p)·c²/2^376 = (a + √(1 + a²))²`. -/
theorem asV_ident {A a c : ℝ} (hc : 0 < c) (ha : a * 2 ^ 188 = A * c) :
    (2 * A * (A + √(A * A + 2 ^ 376 / c ^ 2)) + 2 ^ 376 / c ^ 2) * c ^ 2 / 2 ^ 376 =
      (a + √(1 + a ^ 2)) ^ 2 := by
  have hA : A = a * 2 ^ 188 / c := by field_simp; linarith only [ha]
  have hr := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + a ^ 2)
  have hs : √(A * A + 2 ^ 376 / c ^ 2) = √(1 + a ^ 2) * 2 ^ 188 / c := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √(1 + a ^ 2) * 2 ^ 188 / c)]
    congr 1
    rw [div_pow, mul_pow, hr, hA]; field_simp; ring
  rw [hs, hA]
  field_simp
  rw [show (a + √(1 + a ^ 2)) ^ 2 = a ^ 2 + 2 * a * √(1 + a ^ 2) + √(1 + a ^ 2) ^ 2 by ring, hr]
  ring

/-- `V/Vx - 1` with `P2 = p`: within `2^-145·(1 - 1/u)`. -/
theorem asV_delta1 {A S P2 a c : ℝ} (hA : 0 < A) (hc : 0 < c) (ha : a * 2 ^ 188 = A * c)
    (hP : P2 * c ^ 2 = 2 ^ 376) (hS : |S - √(A * A + P2)| ≤ √(A * A + P2) / 2 ^ 145) :
    |(2 * A * (A + S) + P2) / (2 * A * (A + √(A * A + P2)) + P2) - 1| ≤
      (1 - 1 / (a + √(1 + a ^ 2)) ^ 2) / 2 ^ 145 := by
  have hp : P2 = 2 ^ 376 / c ^ 2 := by field_simp; linarith only [hP]
  have hP0 : 0 < P2 := by rw [hp]; positivity
  set s := √(A * A + P2) with hsd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set Vx := 2 * A * (A + s) + P2 with hVx
  have hV0 : 0 < Vx := by positivity
  have hu : (a + √(1 + a ^ 2)) ^ 2 = Vx * c ^ 2 / 2 ^ 376 := by
    rw [← asV_ident hc ha, hVx, hsd, hp]
  have hu' : 1 / (a + √(1 + a ^ 2)) ^ 2 = P2 / Vx := by
    rw [hu, hp]; field_simp
  rw [hu']
  have e : (2 * A * (A + S) + P2) / Vx - 1 = 2 * A * (S - s) / Vx := by
    field_simp; rw [hVx]; ring
  rw [e, abs_div, abs_of_pos hV0, div_le_iff₀ hV0, abs_mul, abs_of_pos (by positivity : 0 < 2 * A)]
  have h1 : 2 * A * |S - s| ≤ 2 * A * (s / 2 ^ 145) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : (1 - P2 / Vx) / 2 ^ 145 * Vx = 2 * A * (s / 2 ^ 145) + 2 * A * A / 2 ^ 145 := by
    field_simp; rw [hVx]; ring
  have h3 : 0 ≤ 2 * A * A / 2 ^ 145 := by positivity
  linarith only [h1, h2, h3]

/-- `V/Vx - 1` with `P2 = 0` and `c² ≥ 2^378`: within `2^-145`. -/
theorem asV_delta2 {A S : ℝ} {c : ℝ} (hA : 2 ^ 162 ≤ A) (hc : 2 ^ 378 ≤ c ^ 2)
    (hS : |S - √(A * A + 0)| ≤ √(A * A + 0) / 2 ^ 145) :
    |(2 * A * (A + S) + 0) / (2 * A * (A + √(A * A + 2 ^ 376 / c ^ 2)) + 2 ^ 376 / c ^ 2) - 1| ≤
      1 / 2 ^ 145 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  rw [add_zero, Real.sqrt_mul_self hA0.le] at hS
  set p : ℝ := 2 ^ 376 / c ^ 2 with hpd
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 / 4 := by
    rw [hpd, div_le_iff₀ (lt_of_lt_of_le (by positivity) hc)]
    have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have e : (1 : ℝ) / 4 * 2 ^ 378 = 2 ^ 376 := by norm_num
    linarith only [this, e]
  set s := √(A * A + p) with hsd
  have hs1 : A ≤ s := by
    rw [hsd]; exact Real.le_sqrt_of_sq_le (by nlinarith only [hp0])
  have hs2 : s ≤ A + p / (2 * A) := by
    rw [hsd, Real.sqrt_le_left (by positivity)]
    have : (A + p / (2 * A)) ^ 2 = A * A + p + (p / (2 * A)) ^ 2 := by field_simp; ring
    nlinarith only [this, sq_nonneg (p / (2 * A))]
  set Vx := 2 * A * (A + s) + p with hVx
  have hVx4 : 4 * A * A ≤ Vx := by nlinarith only [hs1, hA0, hp0, hVx]
  have hV0 : 0 < Vx := lt_of_lt_of_le (by positivity) hVx4
  have e : (2 * A * (A + S) + 0) / Vx - 1 = (2 * A * (S - A) - 2 * A * (s - A) - p) / Vx := by
    field_simp; rw [hVx]; ring
  rw [e, abs_div, abs_of_pos hV0, div_le_iff₀ hV0]
  have h1 : |2 * A * (S - A)| ≤ 2 * A * (A / 2 ^ 145) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * A)]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : |2 * A * (s - A)| ≤ p := by
    rw [abs_of_nonneg (by nlinarith only [hs1, hA0])]
    have : 2 * A * (p / (2 * A)) = p := by field_simp
    nlinarith only [hs2, hA0, this]
  have h3 := abs_sub (2 * A * (S - A) - 2 * A * (s - A)) p
  have h4 := abs_sub (2 * A * (S - A)) (2 * A * (s - A))
  rw [abs_of_nonneg hp0] at h3
  have h5 : 2 * A * (A / 2 ^ 145) ≤ 1 / 2 ^ 145 * (4 * A * A) / 2 := by ring_nf; rfl
  have h6 : 2 * p ≤ 1 / 2 ^ 145 * (4 * A * A) / 2 := by
    have : (2 : ℝ) ^ 324 ≤ A * A := by
      have := mul_le_mul hA hA (by positivity) hA0.le; norm_num at this ⊢; linarith only [this]
    have : (1 : ℝ) / 2 ≤ 1 / 2 ^ 145 * (4 * A * A) / 2 := by
      have h' : (1 : ℝ) / 2 ≤ 1 / 2 ^ 145 * (4 * 2 ^ 324) / 2 := by norm_num
      linarith only [h', this]
    linarith only [this, hp1]
  have h7 : 1 / 2 ^ 145 * (4 * A * A) ≤ 1 / 2 ^ 145 * Vx :=
    mul_le_mul_of_nonneg_left hVx4 (by positivity)
  linarith only [h1, h2, h3, h4, h5, h6, h7]

end Mathri.Asinh
