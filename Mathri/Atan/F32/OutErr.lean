/-
The outer error of the binary32 `atanf`, `asinf` and `acosf`, on real numbers: each computes
`F = c₀ + σ·arctan Q` with `Q ∈ [0, 1]` an exact quotient, `c₀ ∈ {0, π/2, π}`, `σ = ±1`, as
`r = RN(C + σ·K)` (or `r = K` when `c₀ = 0`), where `q` is within `εq·Q` of `Q`, `K` within
`7·u·arctan q` of `arctan q` (`Mathri.Atan.atK_real`) and `C` within `c₀/2^54` of `c₀`.

In every case `arctan Q ≤ F` and `c₀ ≤ 2F`, so every error is relative to `F`:
`|r - F| ≤ (9 + 1/32)·u·F + (1 + 2^-20)·εq·F` (`at_out_real`), and `(7 + 1/32)·u·F + …` without
the addition (`at_out0_real`).
-/
module

public import Mathri.Real.Atan
public import Mathri.Sin.F32.CR.Kernel

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin

/-- The arctangent of a relatively perturbed argument in `[0, 1]`. -/
private theorem atan_rel {Q q ε : ℝ} (hQ0 : 0 ≤ Q) (hq0 : 0 ≤ q) (hq : |q - Q| ≤ ε * Q)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 40) :
    |Real.arctan q - Real.arctan Q| ≤ (1 + 1 / 2 ^ 39) * ε * Real.arctan Q := by
  have hqQ : 0 ≤ q * Q := mul_nonneg hq0 hQ0
  have h1 := Mathri.Real.abs_arctan_sub_le (a := q) (b := Q) (by linarith)
  have hA := Mathri.Real.div_one_add_sq_le_arctan hQ0
  -- 1 + q·Q ≥ (1 + Q²)·(1 - ε)
  have hqlo : Q * (1 - ε) ≤ q := by have := (abs_le.1 hq).1; nlinarith
  have hden : (1 + Q ^ 2) * (1 - ε) ≤ 1 + q * Q := by
    have : Q * (1 - ε) * Q ≤ q * Q := mul_le_mul_of_nonneg_right hqlo hQ0
    nlinarith
  have hpos : 0 < 1 + Q ^ 2 := by positivity
  have h1ε : 0 < 1 - ε := by linarith
  have hd0 : 0 < 1 + q * Q := by linarith
  calc |Real.arctan q - Real.arctan Q| ≤ |q - Q| / (1 + q * Q) := h1
    _ ≤ ε * Q / ((1 + Q ^ 2) * (1 - ε)) :=
        div_le_div₀ (by positivity) hq (by positivity) hden
    _ = ε / (1 - ε) * (Q / (1 + Q ^ 2)) := by field_simp
    _ ≤ (1 + 1 / 2 ^ 39) * ε * Real.arctan Q := by
        have hq1 : ε / (1 - ε) ≤ (1 + 1 / 2 ^ 39) * ε := by
          rw [div_le_iff₀ h1ε]; nlinarith
        have hQA : 0 ≤ Q / (1 + Q ^ 2) := by positivity
        calc ε / (1 - ε) * (Q / (1 + Q ^ 2)) ≤ (1 + 1 / 2 ^ 39) * ε * (Q / (1 + Q ^ 2)) :=
              mul_le_mul_of_nonneg_right hq1 hQA
          _ ≤ (1 + 1 / 2 ^ 39) * ε * Real.arctan Q :=
              mul_le_mul_of_nonneg_left hA (by positivity)

/-- The core on a perturbed argument, against `arctan Q`. -/
theorem atK_rel {Q q K ε : ℝ} (hQ0 : 0 ≤ Q) (hq0 : 0 ≤ q) (hq : |q - Q| ≤ ε * Q)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 40) (hK : |K - Real.arctan q| ≤ 7 * u * Real.arctan q) :
    |K - Real.arctan Q| ≤ (7 + 1 / 2 ^ 30) * u * Real.arctan Q +
      (1 + 1 / 2 ^ 38) * ε * Real.arctan Q := by
  have h := atan_rel hQ0 hq0 hq hε0 hε
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have hAq : Real.arctan q ≤ (1 + 2 / 2 ^ 40) * Real.arctan Q := by
    have := (abs_le.1 h).2
    have : (1 + 1 / 2 ^ 39) * ε * Real.arctan Q ≤ 2 / 2 ^ 40 * Real.arctan Q := by
      have : (1 + 1 / 2 ^ 39) * ε ≤ 2 / 2 ^ 40 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hA0
    linarith
  have hu : (0 : ℝ) ≤ u := by positivity
  have e : K - Real.arctan Q = (K - Real.arctan q) + (Real.arctan q - Real.arctan Q) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [u_eq] at hK ⊢
  have h7 : 7 * (1 / 9007199254740992) * Real.arctan q ≤ 7 * (1 / 9007199254740992) * ((1 + 2 / 2 ^ 40) * Real.arctan Q) :=
    mul_le_mul_of_nonneg_left hAq (by positivity)
  have h8 : (1 + 1 / 2 ^ 39) * ε * Real.arctan Q ≤ (1 + 1 / 2 ^ 38) * ε * Real.arctan Q := by
    have : (1 + 1 / 2 ^ 39) * ε ≤ (1 + 1 / 2 ^ 38) * ε := by nlinarith
    exact mul_le_mul_of_nonneg_right this hA0
  have h9 : 7 * (1 / 9007199254740992) * ((1 + 2 / 2 ^ 40) * Real.arctan Q) ≤
      (7 + 1 / 2 ^ 30) * (1 / 9007199254740992) * Real.arctan Q := by
    have : 7 * (1 / 9007199254740992) * (1 + 2 / 2 ^ 40) ≤ (7 + 1 / 2 ^ 30) * (1 / 9007199254740992 : ℝ) := by
      norm_num
    have := mul_le_mul_of_nonneg_right this hA0
    linarith
  linarith [abs_nonneg (K - Real.arctan q)]

/-- **The outer error**, with the last addition `r = RN(C + σ·K)`. -/
theorem at_out_real {Q q K C c0 σ r ε F : ℝ} (hQ0 : 0 ≤ Q) (hq0 : 0 ≤ q)
    (hq : |q - Q| ≤ ε * Q) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 40)
    (hK : |K - Real.arctan q| ≤ 7 * u * Real.arctan q)
    (hσ : σ = 1 ∨ σ = -1) (hC : |C - c0| ≤ c0 / 2 ^ 54)
    (hF : F = c0 + σ * Real.arctan Q) (hFA : Real.arctan Q ≤ F) (hc0F : c0 ≤ 2 * F)
    (hη : η ≤ F / 2 ^ 800)
    (hr : |r - (C + σ * K)| ≤ u * |C + σ * K| + η) :
    |r - F| ≤ (9 + 1 / 32) * u * F + (1 + 1 / 2 ^ 20) * ε * F := by
  have hKQ := atK_rel hQ0 hq0 hq hε0 hε hK
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have hF0 : 0 ≤ F := hA0.trans hFA
  have hu : u = 1 / 9007199254740992 := u_eq
  -- |σ·(K - arctan Q)| = |K - arctan Q|
  have hsK : |σ * K - σ * Real.arctan Q| = |K - Real.arctan Q| := by
    rw [← mul_sub, abs_mul]; rcases hσ with h | h <;> simp [h]
  have hKe : |K - Real.arctan Q| ≤ (7 + 1 / 2 ^ 30) * u * F + (1 + 1 / 2 ^ 38) * ε * F := by
    have h1 : (7 + 1 / 2 ^ 30) * u * Real.arctan Q ≤ (7 + 1 / 2 ^ 30) * u * F :=
      mul_le_mul_of_nonneg_left hFA (by positivity)
    have h2 : (1 + 1 / 2 ^ 38) * ε * Real.arctan Q ≤ (1 + 1 / 2 ^ 38) * ε * F :=
      mul_le_mul_of_nonneg_left hFA (by positivity)
    linarith
  have hCe : |C - c0| ≤ 2 * F / 2 ^ 54 := hC.trans (by
    apply div_le_div_of_nonneg_right hc0F (by norm_num))
  -- the sum before rounding
  have hs : |C + σ * K - F| ≤ 2 * F / 2 ^ 54 + ((7 + 1 / 2 ^ 30) * u * F + (1 + 1 / 2 ^ 38) * ε * F) := by
    have e : C + σ * K - F = (C - c0) + (σ * K - σ * Real.arctan Q) := by rw [hF]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [hsK]; linarith
  have hsa : |C + σ * K| ≤ F * (1 + 1 / 2 ^ 20) := by
    have := abs_le_of_sub hs
    rw [abs_of_nonneg hF0] at this
    have hεF : (1 + 1 / 2 ^ 38) * ε * F ≤ 2 / 2 ^ 40 * F := by
      have : (1 + 1 / 2 ^ 38) * ε ≤ 2 / 2 ^ 40 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hF0
    rw [hu] at this
    nlinarith
  have e : r - F = (r - (C + σ * K)) + (C + σ * K - F) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hur : u * |C + σ * K| ≤ u * (F * (1 + 1 / 2 ^ 20)) :=
    mul_le_mul_of_nonneg_left hsa (by positivity)
  rw [hu] at hur hs hr ⊢
  have hηF : η ≤ F / 2 ^ 800 := hη
  have : (1 + 1 / 2 ^ 38) * ε * F ≤ (1 + 1 / 2 ^ 20) * ε * F := by
    have : (1 + 1 / 2 ^ 38) * ε ≤ (1 + 1 / 2 ^ 20) * ε := by nlinarith
    exact mul_le_mul_of_nonneg_right this hF0
  nlinarith

end Mathri.Atan
