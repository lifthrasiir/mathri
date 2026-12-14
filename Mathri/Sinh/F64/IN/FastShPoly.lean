/-
The polynomial fast path of the binary64 `sinh_in` (`shPolyIn`, `2^-26 ≤ a ≤ 1/16`): the pair
`(a, n)` of `mathri_sinh_cr`'s polynomial path, within `(2^-53 + 2^-57)·a³ + 3η` of `sinh a`
(`Mathri.Sinh.shCR_outer`), with the test of `Mathri.Sinh.zStepW` and
the same width `RN(n·2^-50)`, about `2^-52.6·a³`.
-/
module

public import Mathri.Sinh.F64.IN.Near
public import Mathri.Sinh.F64.CR.SinhFastFn
import Mathri.Sinh.F64.CR.Ziv
import Mathri.Sinh.F64.SinhPoly
import Mathri.Exp2.F64.CR.Fast
import Mathri.Real.Sinh
import Mathri.Sinh.F32.Poly
import Mathri.Sinh.F64.CR.SinhFastPoly

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The polynomial path of `sinh_in`, `2^-26 ≤ a ≤ 1/16`: the pair `(a, n)` of `cr` and the test
with the width `RN(n·2^-50)`. -/
noncomputable def shPolyIn (a : Binary64) : Binary64 :=
  let a2 := a * a
  let n := a * a2 * (d64 wS3d + a2 * (d64 wS5d + a2 * (d64 wS7d + a2 * d64 wS9d)))
  zStepW (n * d64 wE50) a n

/-- **The polynomial path of `sinh_in`** on `[2^-26, 1/16]`: not finite, or a strict truncation
of `sinh a`. -/
theorem shPolyIn_spec {a : Binary64} (ha : Fin64 a)
    (h0 : (2 : ℝ) ^ (-26 : ℤ) ≤ val a) (h1 : val a ≤ 1 / 16) :
    ¬ Fin64 (shPolyIn a) ∨ TruncOK (shPolyIn a) (Real.sinh (val a)) := by
  unfold shPolyIn
  simp only
  obtain ⟨⟨f3, r3⟩, ⟨f5, r5⟩, ⟨f7, r7⟩, ⟨f9, r9⟩⟩ := shCoefs64
  have b3 : |val (d64 wS3d)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r3; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have b5 : |val (d64 wS5d)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r5; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have b7 : |val (d64 wS7d)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r7; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have b9 : |val (d64 wS9d)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r9; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hA0 : 0 < val a := lt_of_lt_of_le (zpow_pos (by norm_num) _) h0
  have hA : |val a| ≤ 1 / 8 := abs_le.2 ⟨by linarith only [hA0], by linarith only [h1]⟩
  obtain ⟨g2, e2, a2b⟩ := rn_mul ha ha hA hA (by norm_num)
  obtain ⟨g9, e9, a9⟩ := rn_mul g2 f9 a2b b9 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rn_add f7 g9 b7 a9 (by norm_num)
  obtain ⟨g7', e7', a7'⟩ := rn_mul g2 g7 a2b a7 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rn_add f5 g7' b5 a7' (by norm_num)
  obtain ⟨g5', e5', a5'⟩ := rn_mul g2 g5 a2b a5 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g5' b3 a5' (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul ha g2 hA a2b (by norm_num)
  obtain ⟨gn, en, an⟩ := rn_mul gm g3 am a3 (by norm_num)
  set n := a * (a * a) * (d64 wS3d + a * a * (d64 wS5d + a * a * (d64 wS7d + a * a * d64 wS9d)))
    with hnd
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hηA := sh_η_le (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  have hX0 : 0 ≤ val a * val a := mul_self_nonneg _
  have hX1 : val a * val a ≤ 1 / 64 :=
    (le_abs_self _).trans ((pm hA hA).trans (by norm_num))
  have ep' : |val (a * a) - val a * val a| ≤ u * (val a * val a) + η := by
    rwa [abs_of_nonneg hX0] at e2
  obtain ⟨hq, hq'⟩ := sh_horner u_eq η_le hX0 hX1 ep' r3 r5 r7 r9 e9 e7 e7' e5 e5' e3
  obtain ⟨key, kn0, kn1⟩ := shCR_outer u_eq hA0 h1 hη0 e2 rfl hq hq' em en
    (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))
  -- `a³ ≥ 2^-52·a ≥ 2^-78`, far above `η`
  have h26 : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
  rw [h26] at h0
  have hT0 : 0 ≤ val a ^ 3 := by positivity
  have hX2 : 1 / 2 ^ 52 ≤ val a * val a := by
    have := mul_le_mul h0 h0 (by norm_num) hA0.le; linarith only [this]
  have hT2 : val a / 2 ^ 52 ≤ val a ^ 3 := by
    have := mul_le_mul_of_nonneg_left hX2 hA0.le
    have e : val a * (val a * val a) = val a ^ 3 := by ring
    linarith only [this, e]
  have hT3 : val a ^ 3 ≤ 1 / 2 ^ 12 := by
    have := pow_le_pow_left₀ hA0.le h1 3; linarith only [this]
  have hηT : η ≤ val a ^ 3 / 2 ^ 700 := by linarith only [hηA, hT2, hA0]
  have hn0 : 0 ≤ val n := by linarith only [kn0, hT0, hηT, hT2, hA0]
  -- the width
  obtain ⟨fE, vE⟩ := wE50_spec
  have hnb : |val n| ≤ 1 := by rw [abs_of_nonneg hn0]; linarith only [kn1, hT3, hηT]
  have fe : Fin64 (n * d64 wE50) := mul_fin gn fE (le_2_1023' (by
    rw [vE, abs_mul, abs_of_nonneg hn0]; norm_num; linarith only [hnb, abs_of_nonneg hn0]))
  have ee : |val (n * d64 wE50) - val n * (1 / 2 ^ 50)| ≤ u * |val n * (1 / 2 ^ 50)| + η := by
    rw [mul_val fe, vE]; exact roundAt_err _
  rw [u_val, abs_of_nonneg (mul_nonneg hn0 (by norm_num))] at ee
  obtain ⟨ve1, ve2⟩ := abs_le.1 ee
  have hs := abs_le.1 (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))
  have hA5 : 0 ≤ val a ^ 5 / 120 + val a ^ 7 / 5040 + val a ^ 9 / 362880 := by positivity
  have hA11 : val a ^ 11 / 2 ^ 25 ≤ val a ^ 3 / 6 := by
    have h8 : val a ^ 8 ≤ 1 := pow_le_one₀ hA0.le (h1.trans (by norm_num))
    have := mul_le_mul_of_nonneg_left h8 hT0
    have e : val a ^ 3 * val a ^ 8 = val a ^ 11 := by ring
    linarith only [this, e, hT0]
  have hS0 : val a ≤ Real.sinh (val a) := by linarith only [hs.1, hA5, hA11, hT0]
  have hS1 : Real.sinh (val a) ≤ 1 := by
    have h5 : val a ^ 5 / 120 + val a ^ 7 / 5040 + val a ^ 9 / 362880 ≤ 1 / 2 ^ 12 := by
      have := pow_le_pow_left₀ hA0.le h1 5
      have := pow_le_pow_left₀ hA0.le h1 7
      have := pow_le_pow_left₀ hA0.le h1 9
      norm_num at *; linarith
    have h11 : val a ^ 11 / 2 ^ 25 ≤ 1 / 2 ^ 12 := by linarith only [hA11, hT3]
    linarith only [hs.2, h5, h11, h1, hT3]
  have hSa : |Real.sinh (val a)| = Real.sinh (val a) := abs_of_pos (by linarith only [hS0, hA0])
  have hηs : η ≤ val a ^ 3 / 2 ^ 700 := hηT
  refine zStepW_ok ha gn fe (s := Real.sinh (val a))
    (B := val a ^ 3 * (1 / 2 ^ 53 + 1 / 2 ^ 57) + 3 * η) ?_ ?_ key ?_ ?_ ?_
  · -- `a³ ≤ a/256`
    have hX : val a * val a ≤ 1 / 256 := by nlinarith only [hA0, h1]
    have : val a ^ 3 ≤ val a / 256 := by
      have := mul_le_mul_of_nonneg_left hX hA0.le
      have e : val a * (val a * val a) = val a ^ 3 := by ring
      linarith only [this, e]
    rw [hSa]; linarith only [this, hηs, hS0, hT0]
  · rw [abs_of_nonneg (by linarith only [ve1, hn0, hηT, hT2, hA0, kn0])]
    linarith only [ve1, kn0, hηT, hT2, hA0, hT0, hn0, hη0, h0]
  · rw [hSa, abs_of_nonneg hn0]
    have : val a ^ 3 ≤ val a / 256 := by
      have hX : val a * val a ≤ 1 / 256 := by nlinarith only [hA0, h1]
      have := mul_le_mul_of_nonneg_left hX hA0.le
      have e : val a * (val a * val a) = val a ^ 3 := by ring
      linarith only [this, e]
    linarith only [kn1, this, hηT, hS0, hT0]
  · rw [hSa]
    have : (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 ^ 26 := by norm_num
    linarith only [this, h0, hS0]
  · rw [hSa]; linarith only [hS1]

end Mathri.Sinh
