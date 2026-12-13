/-
Real error bounds of the binary64 `atan`/`asin`/`acos` accurate path (`F = 2^190`):

* `arc_atan_lb`: `arctan t ≥ 2^-28` from `t ≥ 2^-27`;
* `arc_atan_pert`: a relative error `2^-144` on `t ∈ (0, 1]` moves `arctan t` by `2^-143`
  relatively (`arctan t ≥ t/2` there);
* `arc_theta_near`: `θ` within `2^-140·φ·F + 8` of `φ·F`, `φ` within `2^-143` of `φ₀`: `θ` within
  `2^-139·φ₀·F + 8` of `φ₀·F`;
* `arc_comb_id`, `arc_comb_sub`, `arc_comb_add`: the result `V` (`θ`, `P - θ` or `P + θ`, with
  `P` within `2` of `c·F`) within `2^-130·f·F` of `f·F`.
-/
module

import Mathri.Atan.F64.SpecReal
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan

open _root_.Real

/-- `arctan t ≥ 2^-28` from `t ≥ 2^-27`. -/
theorem arc_atan_lb {t : ℝ} (ht : 1 / 2 ^ 27 ≤ t) : 1 / 2 ^ 28 ≤ arctan t := by
  have h1 := Mathri.Real.div_one_add_sq_le_arctan (show (0 : ℝ) ≤ 1 / 2 ^ 27 by norm_num)
  have h2 := arctan_strictMono.monotone ht
  have h3 : (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 ^ 27 / (1 + (1 / 2 ^ 27) ^ 2) := by norm_num
  linarith only [h1, h2, h3]

/-- A relative error `2^-144` on `t₀ ∈ (0, 1]` moves `arctan` by `2^-143` relatively. -/
theorem arc_atan_pert {t t0 : ℝ} (ht : 0 ≤ t) (h0 : 0 < t0) (h1 : t0 ≤ 1)
    (h : |t - t0| ≤ t0 / 2 ^ 144) : |arctan t - arctan t0| ≤ arctan t0 / 2 ^ 143 := by
  have hl := sp64_atan_lip ht h0.le
  have hd := Mathri.Real.div_one_add_sq_le_arctan h0.le
  have hsq : t0 ^ 2 ≤ 1 := by nlinarith
  have hq : t0 / 2 ≤ t0 / (1 + t0 ^ 2) := div_le_div_of_nonneg_left h0.le (by positivity) (by linarith)
  linarith only [hl, hd, hq, h]

/-- `θ` near `φ·F`, `φ` near `φ₀`: `θ` near `φ₀·F`. -/
theorem arc_theta_near {θ P P0 : ℝ} (hθ : |θ - P| ≤ P / 2 ^ 140 + 8)
    (hP : |P - P0| ≤ P0 / 2 ^ 143) : |θ - P0| ≤ P0 / 2 ^ 139 + 8 := by
  rw [abs_le] at hθ hP ⊢
  constructor <;> linarith only [hθ.1, hθ.2, hP.1, hP.2]

/-- `V = θ`, `f = φ ≥ 2^-28`. -/
theorem arc_comb_id {θ φ : ℝ} (hφ : 1 / 2 ^ 28 ≤ φ) (hθ : |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) :
    |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 130 := by
  rw [abs_le] at *
  constructor <;> linarith only [hθ.1, hθ.2, hφ]

/-- `V = P - θ`, `f = c - φ`, `c ≥ π/2`, `φ ≤ π/4`: `θ ≤ P` and the bound. -/
theorem arc_comb_sub {θ φ P c : ℝ} (hφ1 : φ ≤ π / 4) (hc0 : π / 2 ≤ c)
    (hθ : |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) (hP : |P - c * 2 ^ 190| ≤ 2) :
    θ ≤ P ∧ |(P - θ) - (c - φ) * 2 ^ 190| ≤ (c - φ) * 2 ^ 190 / 2 ^ 130 := by
  have hpi := pi_gt_three
  rw [abs_le] at hθ hP
  refine ⟨by linarith only [hθ.2, hP.1, hφ1, hc0, hpi], ?_⟩
  rw [abs_le]
  constructor <;> linarith only [hθ.1, hθ.2, hP.1, hP.2, hφ1, hc0, hpi]

/-- `V = P + θ`, `f = c + φ`, `c ≥ π/2`, `0 ≤ φ`. -/
theorem arc_comb_add {θ φ P c : ℝ} (hφ0 : 0 ≤ φ) (hc0 : π / 2 ≤ c)
    (hθ : |θ - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 139 + 8) (hP : |P - c * 2 ^ 190| ≤ 2) :
    |(P + θ) - (c + φ) * 2 ^ 190| ≤ (c + φ) * 2 ^ 190 / 2 ^ 130 := by
  have hpi := pi_gt_three
  rw [abs_le] at hθ hP ⊢
  constructor <;> linarith only [hθ.1, hθ.2, hP.1, hP.2, hφ0, hc0, hpi]

end Mathri.Atan
