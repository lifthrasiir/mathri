/-
The real arithmetic of the fast path of `mathri_cbrt_cr` with FMA (`Mathri.Cbrt.F64.CR.FastD6`), in
units of `2^-64`: `(1 + lam)(1 + p)` within `4.4` of `W = ∛(2^i·M)/G` through cubes (`d6_cube`), hence
`lam + p` within `7.6` of `W - 1` (`d6_sum`).
-/
module

public import Mathri.Real.Cbrt

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.Real

/-- From cubes near `1` to values. -/
private theorem of_cubes {A W e : ℝ} (hA : 998 / 1000 ≤ A) (hW : 998 / 1000 ≤ W)
    (h : |A ^ 3 - W ^ 3| ≤ e) : |A - W| ≤ e / (298 / 100) := by
  have a1 := mul_le_mul hA hA (by norm_num) (by linarith only [hA])
  have a2 := mul_le_mul hA hW (by norm_num) (by linarith only [hA])
  have a3 := mul_le_mul hW hW (by norm_num) (by linarith only [hW])
  refine (abs_sub_le_of_cubes (c := 298 / 100) (by norm_num) ?_).trans
    (div_le_div_of_nonneg_right h (by norm_num))
  rw [sq, sq]; linarith only [a1, a2, a3]

/-- **The product near `W`.** `G ≈ ∛(c/r)`, `c = 2^i`, `y³ = c·M`. -/
private theorem d6_cube {G r c M lam p y : ℝ} (hG : 0 < G) (hc1 : 1 ≤ c)
    (hMr : |M * r - 1| ≤ 299 / 65536) (hr : 0 < r)
    (gl : c * (1 - 1 / 2 ^ 50) ≤ G ^ 3 * r) (gu : G ^ 3 * r ≤ c * (1 + 1 / 2 ^ 50))
    (hl : |lam| ≤ 1 / 2 ^ 53) (hL : |(G * (1 + lam)) ^ 3 * r - c| ≤ 1 / 2 ^ 100)
    (hp : |p| ≤ 16 / 10000) (hP : |(1 + p) ^ 3 - M * r| ≤ 131 / 10 / 2 ^ 64)
    (hy : y ^ 3 = c * M) (hy0 : 0 < y) :
    |(1 + lam) * (1 + p) - y / G| ≤ 44 / 10 / 2 ^ 64 := by
  have hMr' := abs_le.1 hMr
  have hl' := abs_le.1 hl
  have hp' := abs_le.1 hp
  have hX : 0 < G ^ 3 * r := by positivity
  have hW3 : (y / G) ^ 3 * (G ^ 3 * r) = c * (M * r) := by
    rw [div_pow, hy]; field_simp
  -- `W` is not small
  have hW : 998 / 1000 ≤ y / G := by
    by_contra hlt
    have h3 := pow_lt_pow_left₀ (not_le.1 hlt) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
    have h4 := mul_lt_mul_of_pos_right h3 hX
    rw [hW3] at h4
    have h5 := mul_le_mul_of_nonneg_left hMr'.1 (by linarith only [hc1] : 0 ≤ c)
    norm_num at h4 gu h5
    linarith only [h4, gu, h5, hc1]
  have hA : 998 / 1000 ≤ (1 + lam) * (1 + p) := by
    have h1 : (1 - 1 / 2 ^ 53) * (1 - 16 / 10000) ≤ (1 + lam) * (1 + p) :=
      mul_le_mul (by linarith only [hl'.1]) (by linarith only [hp'.1]) (by norm_num)
        (by linarith only [hl'.1])
    exact le_trans (by norm_num) h1
  refine (of_cubes hA hW (e := 1311 / 100 / 2 ^ 64) ?_).trans (by norm_num)
  have e1 : (((1 + lam) * (1 + p)) ^ 3 - (y / G) ^ 3) * (G ^ 3 * r) =
      ((G * (1 + lam)) ^ 3 * r - c) * (1 + p) ^ 3 + c * ((1 + p) ^ 3 - M * r) := by
    rw [sub_mul, hW3]; ring
  have h3 : |(1 + p) ^ 3| ≤ 2 := by
    have := abs_le.1 hP
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hMr'.1, hMr'.2]
  have h4 : |((1 + lam) * (1 + p)) ^ 3 - (y / G) ^ 3| * (G ^ 3 * r) ≤
      1 / 2 ^ 100 * 2 + c * (131 / 10 / 2 ^ 64) := by
    rw [← abs_of_pos hX, ← abs_mul, e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hL h3 (abs_nonneg _) (by norm_num)
    · rw [abs_mul, abs_of_pos (by linarith only [hc1] : 0 < c)]
      exact mul_le_mul_of_nonneg_left hP (by linarith only [hc1])
  have h5 := mul_le_mul_of_nonneg_left gl (abs_nonneg (((1 + lam) * (1 + p)) ^ 3 - (y / G) ^ 3))
  have h6 : |((1 + lam) * (1 + p)) ^ 3 - (y / G) ^ 3| * (1 - 1 / 2 ^ 50) ≤
      1 / 2 ^ 100 * 2 + 131 / 10 / 2 ^ 64 := by
    refine le_of_mul_le_mul_right ?_ (by linarith only [hc1] : 0 < c)
    linarith only [h4, h5, hc1]
  linarith only [h6]

/-- **`lam + p` near `W - 1`.** -/
theorem d6_sum {G r c M lam p y : ℝ} (hG : 0 < G) (hc1 : 1 ≤ c)
    (hMr : |M * r - 1| ≤ 299 / 65536) (hr : 0 < r)
    (gl : c * (1 - 1 / 2 ^ 50) ≤ G ^ 3 * r) (gu : G ^ 3 * r ≤ c * (1 + 1 / 2 ^ 50))
    (hl : |lam| ≤ 1 / 2 ^ 53) (hL : |(G * (1 + lam)) ^ 3 * r - c| ≤ 1 / 2 ^ 100)
    (hp : |p| ≤ 16 / 10000) (hP : |(1 + p) ^ 3 - M * r| ≤ 131 / 10 / 2 ^ 64)
    (hy : y ^ 3 = c * M) (hy0 : 0 < y) :
    |lam + p - (y / G - 1)| ≤ 77 / 10 / 2 ^ 64 := by
  have h1 := d6_cube hG hc1 hMr hr gl gu hl hL hp hP hy hy0
  have h2 : |lam * p| ≤ 1 / 2 ^ 53 * (16 / 10000) := by
    rw [abs_mul]; exact mul_le_mul hl hp (abs_nonneg _) (by norm_num)
  rw [show lam + p - (y / G - 1) = ((1 + lam) * (1 + p) - y / G) + -(lam * p) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add h1 h2).trans (by norm_num)

/-- `P` is small, from its cube. -/
theorem p_small {p t : ℝ} (h1 : -(29901 / 6553600 : ℝ) ≤ t) (h2 : t ≤ 29901 / 6553600)
    (h : |(1 + p) ^ 3 - (1 + t)| ≤ 5 / 2 ^ 64) : |p| ≤ 153 / 100000 := by
  have h' := abs_le.1 h
  rw [abs_le]
  constructor
  · by_contra hlt
    have hlt := pow3_strictMono (show 1 + p < 99847 / 100000 by linarith only [not_le.1 hlt])
    norm_num at hlt h'
    linarith only [hlt, h'.1, h1]
  · by_contra hlt
    have hlt := pow3_strictMono (show 100153 / 100000 < 1 + p by linarith only [not_le.1 hlt])
    norm_num at hlt h'
    linarith only [hlt, h'.2, h2]

end Mathri.Cbrt.F64
