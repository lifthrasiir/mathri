/-
A rational `p` for `π` in the Taylor polynomial of `sin(πr)/r` (`piSinT`), for the CellPoly
`sinpif` and `cospif` (docs/pif.md, "CellPoly"). The coefficients of the polynomial differ from
Taylor's by much more than the polynomial from `sin(πr)/r`, so `interval` has to carry `π` to many
bits through high powers; with `p` in its place the residual is a rational polynomial in `S`, and
`piSinT_q` bounds the change by `pDelta δ N` for `|π - p| ≤ δ`. `piSinT_t` then puts short
binary numbers `t j` within `τ` of the coefficients `p^(2j+3)/(2j+3)!`, so that `interval` works on
small rationals.
-/
module

public import Mathri.Pi.F32.Poly

@[expose] public section

namespace Mathri.Pi

open Finset

/-- `piSinT` with `p` in place of `π`. -/
noncomputable def pSinTQ (p : ℝ) (N : ℕ) (S : ℝ) : ℝ :=
  ∑ j ∈ range N, (-1 : ℝ) ^ (j + 1) * p ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) * S ^ (j + 1)

/-- The change from `π` to `p`, for `|π - p| ≤ δ`, `|p| ≤ 4` and `0 ≤ S ≤ 1/4`. -/
noncomputable def pDelta (δ : ℝ) (N : ℕ) : ℝ :=
  δ * (1 + ∑ j ∈ range N,
    ((2 * j + 3 : ℕ) : ℝ) * 4 ^ (2 * j + 2) / ((2 * j + 3).factorial : ℝ) * (1 / 4) ^ (j + 1))

private theorem term_le {p δ : ℝ} (hp : |Real.pi - p| ≤ δ) (hp4 : |p| ≤ 4) (j : ℕ) {S : ℝ}
    (h0 : 0 ≤ S) (h1 : S ≤ 1 / 4) :
    |(-1 : ℝ) ^ (j + 1) * (p ^ (2 * j + 3) - Real.pi ^ (2 * j + 3)) /
        ((2 * j + 3).factorial : ℝ) * S ^ (j + 1)| ≤
      δ * (((2 * j + 3 : ℕ) : ℝ) * 4 ^ (2 * j + 2) / ((2 * j + 3).factorial : ℝ) *
        (1 / 4) ^ (j + 1)) := by
  have hf : (0 : ℝ) < ((2 * j + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hp
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hf, abs_pow, abs_of_nonneg h0]
  have hpi4 : |Real.pi| ≤ 4 := by rw [abs_of_pos Real.pi_pos]; exact Real.pi_le_four
  have hd := abs_pow_sub_pow_le p Real.pi (2 * j + 3)
  rw [show 2 * j + 3 - 1 = 2 * j + 2 by omega, abs_sub_comm p] at hd
  have hm : max |p| |Real.pi| ^ (2 * j + 2) ≤ 4 ^ (2 * j + 2) :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hp4 hpi4) _
  have hD : |p ^ (2 * j + 3) - Real.pi ^ (2 * j + 3)| ≤ δ * ((2 * j + 3 : ℕ) : ℝ) * 4 ^ (2 * j + 2) :=
    hd.trans (by gcongr)
  have hD0 : 0 ≤ δ * ((2 * j + 3 : ℕ) : ℝ) * 4 ^ (2 * j + 2) / ((2 * j + 3).factorial : ℝ) := by
    positivity
  have hS : S ^ (j + 1) ≤ (1 / 4) ^ (j + 1) := pow_le_pow_left₀ h0 h1 _
  calc |p ^ (2 * j + 3) - Real.pi ^ (2 * j + 3)| / ((2 * j + 3).factorial : ℝ) * S ^ (j + 1)
      ≤ δ * ((2 * j + 3 : ℕ) : ℝ) * 4 ^ (2 * j + 2) / ((2 * j + 3).factorial : ℝ) *
          (1 / 4) ^ (j + 1) := by gcongr
    _ = _ := by ring

/-- **From `π` to `p`** in the residual of a polynomial `Q` against Taylor's. -/
theorem piSinT_q {p δ : ℝ} (hp : |Real.pi - p| ≤ δ) (hp4 : |p| ≤ 4) (N : ℕ) {S : ℝ}
    (h0 : 0 ≤ S) (h1 : S ≤ 1 / 4) (Q : ℝ) :
    |Q - Real.pi - piSinT N S| ≤ |Q - p - pSinTQ p N S| + pDelta δ N := by
  have hT : pSinTQ p N S - piSinT N S = ∑ j ∈ range N, (-1 : ℝ) ^ (j + 1) *
      (p ^ (2 * j + 3) - Real.pi ^ (2 * j + 3)) / ((2 * j + 3).factorial : ℝ) * S ^ (j + 1) := by
    unfold pSinTQ piSinT
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hsum : |pSinTQ p N S - piSinT N S| ≤ ∑ j ∈ range N, δ *
      (((2 * j + 3 : ℕ) : ℝ) * 4 ^ (2 * j + 2) / ((2 * j + 3).factorial : ℝ) * (1 / 4) ^ (j + 1)) := by
    rw [hT]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => term_le hp hp4 j h0 h1)
  have e : Q - Real.pi - piSinT N S =
      (Q - p - pSinTQ p N S) + (p - Real.pi) + (pSinTQ p N S - piSinT N S) := by ring
  rw [e]
  have h2 : |p - Real.pi| ≤ δ := by rw [abs_sub_comm]; exact hp
  have h3 := abs_add_le (Q - p - pSinTQ p N S + (p - Real.pi)) (pSinTQ p N S - piSinT N S)
  have h4 := abs_add_le (Q - p - pSinTQ p N S) (p - Real.pi)
  unfold pDelta
  rw [mul_add, mul_one, mul_sum]
  linarith only [h2, h3, h4, hsum]

/-- The Taylor part with the coefficients `t j`. -/
noncomputable def pSinTT (t : ℕ → ℝ) (N : ℕ) (S : ℝ) : ℝ :=
  ∑ j ∈ range N, (-1 : ℝ) ^ (j + 1) * t j * S ^ (j + 1)

/-- **From `p` to the coefficients `t j`**, each within `τ` of `p^(2j+3)/(2j+3)!`. -/
theorem pSinTQ_t {p τ : ℝ} {t : ℕ → ℝ} (N : ℕ)
    (ht : ∀ j < N, |p ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) - t j| ≤ τ) {S : ℝ}
    (h0 : 0 ≤ S) (h1 : S ≤ 1 / 4) :
    |pSinTQ p N S - pSinTT t N S| ≤ N * τ := by
  have e : pSinTQ p N S - pSinTT t N S = ∑ j ∈ range N, (-1 : ℝ) ^ (j + 1) *
      (p ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) - t j) * S ^ (j + 1) := by
    unfold pSinTQ pSinTT
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hS1 : ∀ j : ℕ, S ^ (j + 1) ≤ 1 := fun j => pow_le_one₀ h0 (by linarith only [h1])
  calc ∑ j ∈ range N, |(-1 : ℝ) ^ (j + 1) *
        (p ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) - t j) * S ^ (j + 1)|
      ≤ ∑ _j ∈ range N, τ := sum_le_sum fun j hj => by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
          abs_of_nonneg h0]
        have := ht j (mem_range.1 hj)
        have h2 := hS1 j
        have h3 : 0 ≤ S ^ (j + 1) := pow_nonneg h0 _
        calc _ ≤ τ * S ^ (j + 1) := by gcongr
          _ ≤ τ * 1 := by gcongr; exact (abs_nonneg _).trans this
          _ = τ := mul_one τ
    _ = N * τ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **From `π` to `p` and the `t j`.** -/
theorem piSinT_t {p δ τ : ℝ} {t : ℕ → ℝ} (hp : |Real.pi - p| ≤ δ) (hp4 : |p| ≤ 4) (N : ℕ)
    (ht : ∀ j < N, |p ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) - t j| ≤ τ) {S : ℝ}
    (h0 : 0 ≤ S) (h1 : S ≤ 1 / 4) (Q : ℝ) :
    |Q - Real.pi - piSinT N S| ≤ |Q - p - pSinTT t N S| + (pDelta δ N + N * τ) := by
  have a := piSinT_q hp hp4 N h0 h1 Q
  have b := pSinTQ_t N ht h0 h1
  have c := abs_sub_le (Q - p - pSinTQ p N S) (Q - p - pSinTT t N S) 0
  rw [sub_zero, sub_zero, show Q - p - pSinTQ p N S - (Q - p - pSinTT t N S) =
    -(pSinTQ p N S - pSinTT t N S) by ring, abs_neg] at c
  linarith only [a, b, c]

end Mathri.Pi
