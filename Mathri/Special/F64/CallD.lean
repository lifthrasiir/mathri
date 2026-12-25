/-
A proved binary64 program of one argument as a function of another program (`callD`), and what a
result computed from it by one or two more operations is worth: an error bound in ulps read as a
relative one (`ulp64_le`), and a binary64 value within `2^-30` relatively of a real, rounded to
binary32, within an ulp of it (`rnd_p0`).
-/
module

public import Mathri.IR
public import Mathri.F64.Cvt
public import Mathri.F64.EFT
public import Mathri.F32.EFT
import Mathri.F32.Class
import Mathlib.Tactic.Linarith

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The body of a binary64 program, as a C function `name`, on `a`. -/
def callD (name : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) name .dontCare f.body (.tcons a .tnil)

theorem callD_eval (name : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (callD name f a).eval ρ = f.run (a.eval ρ) := rfl

/-- An ulp is at most `2^-52` of the value and the subnormal spacing. -/
theorem ulp64_le (v : ℝ) : ulp v ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 1074 := by
  have e : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by rw [zpow_neg, one_div]; norm_cast
  have h0 := abs_nonneg v
  have small : ∀ w : ℝ, w ≠ 0 → |w| < 2 ^ (-1021 : ℤ) → ulp w ≤ 1 / 2 ^ 1074 := fun w hw h => by
    have := ulp_le_of_lt hw (by norm_num) h
    rwa [show (-1021 - 53 : ℤ) = -1074 by norm_num, e] at this
  by_cases hs : |v| < 2 ^ (-1021 : ℤ)
  · have : ulp v ≤ 1 / 2 ^ 1074 := by
      by_cases hv : v = 0
      · have hw : (2 : ℝ) ^ (-1022 : ℤ) ≠ 0 := (two_zpow_pos _).ne'
        have hp := two_zpow_pos (-1022)
        refine le_trans (Model.ulpAt_mono fmt ?_) (small _ hw ?_)
        · rw [hv, abs_zero]; exact abs_nonneg _
        · rw [abs_of_pos hp]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      · exact small v hv hs
    have h1 : 0 ≤ 1 / 2 ^ 52 * |v| := by positivity
    linarith only [this, h1]
  · have hv : v ≠ 0 := by
      intro h; apply hs; rw [h, abs_zero]; exact two_zpow_pos _
    obtain ⟨E, h1, h2⟩ := exists_binade hv
    have hE : -1021 ≤ E := by
      have := lt_of_le_of_lt (not_lt.1 hs) h2
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have h3 := ulp_le_of_lt hv (by omega) h2
    have h4 : (2 : ℝ) ^ (E + 1 - 53) = 1 / 2 ^ 52 * 2 ^ E := by
      rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [h4] at h3
    have h5 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
    have h6 : 1 / 2 ^ 52 * (2 : ℝ) ^ E ≤ 1 / 2 ^ 52 * |v| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h3, h5, h6]

/-- An error of `2^p` ulp, `p ≤ 9`, relatively. -/
theorem rel_of_ulp {y v : ℝ} {p : ℤ} (hp : p ≤ 9) (h : |y - v| ≤ 2 ^ p * ulp v) :
    |y - v| ≤ 1 / 2 ^ 43 * |v| + 1 / 2 ^ 1000 := by
  have h1 := ulp64_le v
  have h0 : 0 ≤ ulp v := le_trans (by positivity) (ulp_ge v)
  have h2 : (2 : ℝ) ^ p ≤ 2 ^ (9 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
  have h3 : (2 : ℝ) ^ p * ulp v ≤ 512 * (1 / 2 ^ 52 * |v| + 1 / 2 ^ 1074) := by
    refine mul_le_mul (h2.trans (by norm_num)) h1 h0 (by norm_num)
  have h4 : 512 * (1 / 2 ^ 1074 : ℝ) ≤ 1 / 2 ^ 1000 := by
    rw [show (2 : ℝ) ^ 1074 = 2 ^ 1000 * 2 ^ 74 by rw [← pow_add], one_div, mul_inv, one_div]
    have : (0 : ℝ) ≤ (2 ^ 1000 : ℝ)⁻¹ := by positivity
    nlinarith only [this]
  linarith only [h, h3, h4]

/-- One rounding, coarsely. -/
theorem rn64 (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have h := roundAt_err z
  have h1 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h2 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold u η at h
  rw [h1] at h
  linarith only [h, h2]

/-- **A binary64 result rounded to binary32 is within an ulp** of a real it is within `2^-30` of
relatively, up to `2^-200`. -/
theorem rnd_p0 {y : Binary64} {v : ℝ} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ (127 : ℤ))
    (h : |val y - v| ≤ 1 / 2 ^ 30 * |v| + 1 / 2 ^ 200) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  obtain ⟨f, e⟩ := rnd_spec fy hy
  refine ⟨f, ?_⟩
  rw [e, zpow_zero, one_mul]
  exact F32.faithful (rnd_half h)
where
  rnd_half {z v : ℝ} (h : |z - v| ≤ 1 / 2 ^ 30 * |v| + 1 / 2 ^ 200) : |z - v| ≤ F32.ulp v / 2 := by
    have h1 := F32.ulp_ge v
    obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
    have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
      rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
    have h3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 8 * (1 / 2 ^ 149) := by norm_num
    have h0 := abs_nonneg v
    linarith only [h, h1, h2, h3, h0]

/-- `rnd` of a binary64 zero is a zero. -/
theorem rnd_zero {y : Binary64} (fy : Fin64 y) (h : val y = 0) :
    F32.Fin32 (rndF y) ∧ F32.val (rndF y) = 0 := by
  obtain ⟨f, e⟩ := rnd_spec fy (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [e, h, F32.roundAt_of_onGrid F32.onGrid_zero]⟩

end Mathri.F64
