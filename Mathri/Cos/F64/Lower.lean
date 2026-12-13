/-
Away from the zeros of `cos`, `cos` is away from zero: no finite binary64 is within `17·2^-65` of an
odd multiple of π/2 (`F64.PiDistHCert` on `2x`), so `|cos x| ≥ 2^-61` on every finite binary64, the
bound the kernels of the `sin` family ask of `sin(x + π/2)`.

The closest double, `0x1.6ac5b262ca1ffp+849`, is at `2^-60.89` from an odd multiple of π/2: Jordan's
inequality, which `Mathri.Sin.sin_lower` uses, loses too much here, so the bound goes through
`sin y > y - y³/6`.
-/
module

public import Mathri.F64.PiDistHCert
public import Mathri.Sin.F64.Core

@[expose] public section

namespace Mathri.Cos

open Mathri.F64

set_option maxRecDepth 10000

/-- No grid point below `2^1024` is within `17·2^-65` of an odd multiple of π/2. -/
private theorem half_pi_dist {x : ℝ} (hx : OnGrid x) (hM : |x| < 2 ^ (1024 : ℤ)) (j : ℤ) :
    17 / 2 ^ 65 ≤ |x - (2 * j + 1) * (Real.pi / 2)| := by
  have h2 : OnGrid (2 * x) := by
    obtain ⟨m, e, rfl, hm, he⟩ := hx
    exact ⟨m, e + 1, by rw [zpow_add_one₀ two_ne_zero]; ring, hm, by omega⟩
  have h2M : |2 * x| < 2 ^ (1025 : ℤ) := by
    rw [abs_mul, abs_two, show (1025 : ℤ) = 1024 + 1 by norm_num, zpow_add_one₀ two_ne_zero]
    generalize (2 : ℝ) ^ (1024 : ℤ) = M at hM ⊢
    linarith
  have := Mathri.F64.PiDistHCert.pi_dist h2 h2M (2 * j + 1) (by omega)
  have e : 2 * x - ((2 * j + 1 : ℤ) : ℝ) * Real.pi = 2 * (x - (2 * j + 1) * (Real.pi / 2)) := by
    push_cast; ring
  rw [e, abs_mul, abs_two] at this
  linarith

/-- `|cos x| ≥ 2^-61` for every real at least `17·2^-65` from every odd multiple of π/2. -/
private theorem cos_lower {x : ℝ} (hd : ∀ j : ℤ, 17 / 2 ^ 65 ≤ |x - (2 * j + 1) * (Real.pi / 2)|) :
    1 / 2 ^ 61 ≤ |Real.cos x| := by
  set k := round ((x + Real.pi / 2) / Real.pi) with hk
  have hpi := Real.pi_pos
  set y := x + Real.pi / 2 - k * Real.pi with hydef
  have hy : |y| ≤ Real.pi / 2 := by
    have h := abs_sub_round ((x + Real.pi / 2) / Real.pi)
    rw [← hk] at h
    have e : y = ((x + Real.pi / 2) / Real.pi - k) * Real.pi := by rw [hydef]; field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    nlinarith [abs_nonneg ((x + Real.pi / 2) / Real.pi - k)]
  have hs : |Real.cos x| = |Real.sin y| := by
    rw [hydef, Real.sin_sub_int_mul_pi, Real.sin_add_pi_div_two, abs_mul, abs_zpow, abs_neg,
      abs_one, one_zpow, one_mul]
  have hδ : 17 / 2 ^ 65 ≤ |y| := by
    have := hd (k - 1)
    rwa [show x - (2 * ((k - 1 : ℤ) : ℝ) + 1) * (Real.pi / 2) = y by rw [hydef]; push_cast; ring]
      at this
  -- `sin` grows on `[0, π/2]`, and `sin t > t - t³/6` for `t > 0`
  have hsin : Real.sin (17 / 2 ^ 65) ≤ |Real.sin y| := by
    have hm : Real.sin (17 / 2 ^ 65) ≤ Real.sin |y| :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [show (0 : ℝ) < 17 / 2 ^ 65 by positivity])
        hy hδ
    refine hm.trans ?_
    rcases abs_choice y with h | h <;> rw [h]
    · exact le_abs_self _
    · rw [Real.sin_neg]; exact neg_le_abs _
  have hc := Real.sin_gt_sub_cube (x := 17 / 2 ^ 65) (by positivity)
  rw [hs]
  linarith [show (1 : ℝ) / 2 ^ 61 ≤ 17 / 2 ^ 65 - (17 / 2 ^ 65) ^ 3 / 6 by norm_num]

/-- **`|cos x| ≥ 2^-61` on every finite binary64.** -/
theorem d1_cos_lower {x : ℝ} (hx : OnGrid x) (hM : |x| < 2 ^ (1024 : ℤ)) :
    1 / 2 ^ 61 ≤ |Real.cos x| :=
  cos_lower (half_pi_dist hx hM)

end Mathri.Cos
