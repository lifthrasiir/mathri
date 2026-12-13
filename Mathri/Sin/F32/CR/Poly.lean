/-
The polynomial hypotheses of the correctly rounded kernel (`crK_sin`'s `hpc`, `hps`) from
obligations in `S = t²` that `interval` proves: the Taylor polynomials of `cos` and `sin(v)/v` at
`v = k·t` (`k = π/128`) are collected by powers of `S`, so the difference with the kernel's
polynomial is a cubic in `S` with small coefficients, and boxes see no cancellation.
-/
module

public import Mathri.Sin.OddPolyApprox
public import Mathri.Real.CosTaylor
public import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin

open Finset

/-- `cos v` to degree 6, with its remainder. -/
theorem cos_taylor6 (v : ℝ) :
    |Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720)| ≤ |v| ^ 8 / 40320 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le v 7
  rw [show 7 + 1 = 2 * 3 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `sin v` to degree 7, with its degree-9 remainder. -/
theorem sin_taylor7 (v : ℝ) :
    |Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040)| ≤ |v| ^ 9 / 362880 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le v 8
  rw [Finset.sum_range_succ, show 8 = 2 * 3 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at h
  have h8 : iteratedDeriv (2 * 3 + 2) Real.sin 0 = 0 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [h8] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `k·τ` for the reduced range `τ = 1/2 + 2^-19`. -/
theorem kτ_le {t : ℝ} (ht : |t| ≤ 1 / 2 + 1 / 2 ^ 19) : |Real.pi / 128 * t| ≤ 1 / 81 := by
  have h := Mathri.Real.le_piHi96
  unfold Mathri.Real.piHi96 at h; push_cast at h
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
  calc Real.pi / 128 * |t| ≤ Real.pi / 128 * (1 / 2 + 1 / 2 ^ 19) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ 1 / 81 := by nlinarith

/-- The even polynomial against `cos(k t)`. -/
theorem crPoly_cos {c0 d0 d1 εc : ℝ}
    (hob : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |(c0 - 1) + S * (c0 * d0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (c0 * d1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hεc : 0 ≤ εc) {t : ℝ} (ht : |t| ≤ 1 / 2 + 1 / 2 ^ 19) :
    |c0 * (1 + t * t * (d0 + d1 * (t * t))) - Real.cos (Real.pi / 128 * t)| ≤
      εc * Real.cos (Real.pi / 128 * t) := by
  have hS : t * t ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2) := by
    refine ⟨mul_self_nonneg t, ?_⟩
    rw [← abs_mul_abs_self, sq]; exact mul_le_mul ht ht (abs_nonneg _) (by positivity)
  have h := hob (t * t) hS
  set v := Real.pi / 128 * t with hv
  have hT := cos_taylor6 v
  have hv8 : |v| ^ 8 / 40320 ≤ 1 / 2 ^ 65 := by
    have h1 := kτ_le ht; rw [← hv] at h1
    have h2 : |v| ^ 8 ≤ (1 / 81) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) h1 8
    calc |v| ^ 8 / 40320 ≤ (1 / 81) ^ 8 / 40320 := by gcongr
      _ ≤ 1 / 2 ^ 65 := by norm_num
  have hcos : 1 - v ^ 2 / 2 ≤ Real.cos v := Real.one_sub_sq_div_two_le_cos
  have e : c0 * (1 + t * t * (d0 + d1 * (t * t))) - Real.cos v =
      ((c0 - 1) + t * t * (c0 * d0 + (Real.pi / 128) ^ 2 / 2) +
        (t * t) ^ 2 * (c0 * d1 - (Real.pi / 128) ^ 4 / 24) + (t * t) ^ 3 * ((Real.pi / 128) ^ 6 / 720)) -
      (Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720)) := by
    rw [hv]; ring
  have e2 : 1 - (Real.pi / 128) ^ 2 * (t * t) / 2 = 1 - v ^ 2 / 2 := by rw [hv]; ring
  rw [e2] at h
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : εc * (1 - v ^ 2 / 2) ≤ εc * Real.cos v := mul_le_mul_of_nonneg_left hcos hεc
  linarith

/-- The odd polynomial against `sin(k t)`. -/
theorem crPoly_sin {s0 e0 e1 εs : ℝ}
    (hob : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |(s0 - 1) + S * (s0 * e0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (s0 * e1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    (hεs : 0 ≤ εs) {t : ℝ} (ht : |t| ≤ 1 / 2 + 1 / 2 ^ 19) :
    |s0 * (Real.pi / 128) * t * (1 + t * t * (e0 + e1 * (t * t))) - Real.sin (Real.pi / 128 * t)| ≤
      εs * |Real.sin (Real.pi / 128 * t)| := by
  have hS : t * t ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2) := by
    refine ⟨mul_self_nonneg t, ?_⟩
    rw [← abs_mul_abs_self, sq]; exact mul_le_mul ht ht (abs_nonneg _) (by positivity)
  have h := hob (t * t) hS
  set v := Real.pi / 128 * t with hv
  have hT := sin_taylor7 v
  have hvb := kτ_le ht
  rw [← hv] at hvb
  have hv0 := abs_nonneg v
  have hv9 : |v| ^ 9 / 362880 ≤ |v| * (1 / 2 ^ 68) := by
    have : |v| ^ 8 ≤ (1 / 81) ^ 8 := pow_le_pow_left₀ hv0 hvb 8
    have h2 : |v| ^ 9 = |v| * |v| ^ 8 := by ring
    rw [h2, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hv0
    calc |v| ^ 8 / 362880 ≤ (1 / 81) ^ 8 / 362880 := by gcongr
      _ ≤ 1 / 2 ^ 68 := by norm_num
  -- `|sin v| ≥ |v|·(1 - v²/6)`
  have hsin : |v| * (1 - v ^ 2 / 6) ≤ |Real.sin v| := by
    have := Mathri.Real.abs_sin_ge v
    have hv2 : v ^ 2 ≤ 1 / 6561 := by
      have : |v| ^ 2 ≤ (1 / 81) ^ 2 := pow_le_pow_left₀ hv0 hvb 2
      rw [sq_abs] at this; norm_num at this ⊢; linarith
    have h4 : 0 ≤ (v ^ 2) ^ 2 / 120 - (v ^ 2) ^ 3 / 5040 := by
      have : 0 ≤ v ^ 2 := sq_nonneg v
      have : (v ^ 2) ^ 3 ≤ (v ^ 2) ^ 2 * (1 / 6561) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left hv2 (by positivity)
      have : 0 ≤ (v ^ 2) ^ 2 := by positivity
      linarith
    have : |v| * (1 - v ^ 2 / 6) ≤ |v| * (1 - v ^ 2 / 6 + (v ^ 2) ^ 2 / 120 - (v ^ 2) ^ 3 / 5040) :=
      mul_le_mul_of_nonneg_left (by linarith) hv0
    linarith
  set D := (s0 - 1) + t * t * (s0 * e0 + (Real.pi / 128) ^ 2 / 6) +
    (t * t) ^ 2 * (s0 * e1 - (Real.pi / 128) ^ 4 / 120) + (t * t) ^ 3 * ((Real.pi / 128) ^ 6 / 5040)
  have e : s0 * (Real.pi / 128) * t * (1 + t * t * (e0 + e1 * (t * t))) - Real.sin v =
      v * D - (Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040)) := by
    simp only [D, hv]; ring
  have e2 : 1 - (Real.pi / 128) ^ 2 * (t * t) / 6 = 1 - v ^ 2 / 6 := by rw [hv]; ring
  rw [e2] at h
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h3 : |v| * (|D| + 1 / 2 ^ 68) ≤ |v| * (εs * (1 - v ^ 2 / 6)) :=
    mul_le_mul_of_nonneg_left h hv0
  have h4 : εs * (|v| * (1 - v ^ 2 / 6)) ≤ εs * |Real.sin v| := mul_le_mul_of_nonneg_left hsin hεs
  nlinarith

end Mathri.Sin
