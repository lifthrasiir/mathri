/-
Lower bounds on `|sin x|` and `|cos x|` at binary32 inputs, for `tanf`: from `2^-12` to `2^20`
both are at least `2^-32`, as `2x` is at least `2^-30` away from every nonzero multiple of π
(`F32.PiDistHCert`) and `sin 2x = 2·sin x·cos x`; from `2^20` on both are at least `2^-61`, as for
every double (`Mathri.Sin.d1_sin_lower`, `Mathri.Cos.d1_cos_lower`).
-/
module

public import Mathri.F32.PiDistHCert
public import Mathri.Cos.F64.Lower
public import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Tan

open FloatLib.Floats

/-- `|sin y| ≥ 2^-31` for `|y| ≥ 2^-11` at least `2^-30` away from every nonzero multiple of π
(Jordan's inequality, as `Mathri.Sin.sin_lower`). -/
private theorem sin_lower30 {y : ℝ} (hy : 1 / 2 ^ 11 ≤ |y|)
    (hd : ∀ k : ℤ, k ≠ 0 → 1 / 2 ^ 30 ≤ |y - k * Real.pi|) : 1 / 2 ^ 31 ≤ |Real.sin y| := by
  set k := round (y / Real.pi) with hk
  have hpi := Real.pi_pos
  have hz : |y - k * Real.pi| ≤ Real.pi / 2 := by
    have h := abs_sub_round (y / Real.pi)
    rw [← hk] at h
    have e : y - k * Real.pi = (y / Real.pi - k) * Real.pi := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    nlinarith [abs_nonneg (y / Real.pi - k)]
  have hs : |Real.sin y| = |Real.sin (y - k * Real.pi)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  set z := y - k * Real.pi with hzdef
  have hj : 2 / Real.pi * |z| ≤ |Real.sin z| := by
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hz ⊢
      exact (Real.mul_le_sin h0 hz).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hz ⊢
      have := Real.mul_le_sin (neg_nonneg.2 h0) hz
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hz30 : 1 / 2 ^ 30 ≤ |z| := by
    by_cases hk0 : k = 0
    · rw [hzdef, hk0]; simp only [Int.cast_zero, zero_mul, sub_zero]
      exact le_trans (by norm_num) hy
    · exact hd k hk0
  have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; linarith [Real.pi_le_four]
  rw [hs]
  have : 1 / 2 * (1 / 2 ^ 30) ≤ 2 / Real.pi * |z| :=
    mul_le_mul h2pi hz30 (by norm_num) (by positivity)
  linarith

/-- **Below `2^20`**: `|sin x|, |cos x| ≥ 2^-32`, and `|sin x|·|cos x| ≥ 2^-32`, for every binary32
`2^-12 ≤ |x| < 2^20`. -/
theorem f32_sincos_lower {x : ℝ} (hx : F32.OnGrid x) (hlo : 1 / 2 ^ 12 ≤ |x|) (hhi : |x| < 2 ^ 20) :
    1 / 2 ^ 32 ≤ |Real.sin x| ∧ 1 / 2 ^ 32 ≤ |Real.cos x| ∧
      1 / 2 ^ 32 ≤ |Real.sin x| * |Real.cos x| := by
  have h2 : F32.OnGrid (2 * x) := by
    obtain ⟨m, e, rfl, hm, he⟩ := hx
    exact ⟨m, e + 1, by rw [zpow_add_one₀ two_ne_zero]; ring, hm, by omega⟩
  have h2M : |2 * x| < 2 ^ (21 : ℤ) := by
    rw [abs_mul, abs_two]; norm_num; linarith
  have hs2 := sin_lower30 (y := 2 * x) (by rw [abs_mul, abs_two]; linarith)
    (fun k hk => Mathri.F32.PiDistHCert.pi_dist h2 h2M k hk)
  rw [Real.sin_two_mul, abs_mul, abs_mul, abs_two] at hs2
  have hs1 := Real.abs_sin_le_one x
  have hc1 := Real.abs_cos_le_one x
  have hs0 := abs_nonneg (Real.sin x)
  have hc0 := abs_nonneg (Real.cos x)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- A binary32 grid point is a binary64 grid point. -/
private theorem f64_onGrid_of_f32 {x : ℝ} (hx : F32.OnGrid x) : F64.OnGrid x := by
  obtain ⟨m, e, rfl, hm, he⟩ := hx
  exact ⟨m, e, rfl, hm.trans (by norm_num), by omega⟩

set_option maxRecDepth 10000 in
/-- **From `2^20` on**: `|sin x|, |cos x| ≥ 2^-61`, and `|sin x|·|cos x| ≥ 2^-62`, for every
finite binary32 `|x| ≥ 2^-26` (one of the two is at least `1/2`, as `sin² + cos² = 1`). -/
theorem f32_sincos_lower61 {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 26 ≤ |F32.val x|) :
    1 / 2 ^ 61 ≤ |Real.sin (F32.val x)| ∧ 1 / 2 ^ 61 ≤ |Real.cos (F32.val x)| ∧
      1 / 2 ^ 62 ≤ |Real.sin (F32.val x)| * |Real.cos (F32.val x)| := by
  have hg := f64_onGrid_of_f32 (F32.onGrid_val hx)
  have hM : |F32.val x| < 2 ^ (1024 : ℤ) :=
    (F32.abs_val_lt x hx).trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have hs := Mathri.Sin.d1_sin_lower hg hlo hM
  have hc := Mathri.Cos.d1_cos_lower hg hM
  refine ⟨hs, hc, ?_⟩
  have h1 := Real.sin_sq_add_cos_sq (F32.val x)
  have hs0 := abs_nonneg (Real.sin (F32.val x))
  have hc0 := abs_nonneg (Real.cos (F32.val x))
  rw [← sq_abs (Real.sin _), ← sq_abs (Real.cos _)] at h1
  by_cases hb : 1 / 2 ≤ |Real.sin (F32.val x)|
  · nlinarith
  · have : 1 / 2 ≤ |Real.cos (F32.val x)| := by nlinarith
    nlinarith

end Mathri.Tan
