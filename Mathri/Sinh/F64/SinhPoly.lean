/-
The binary64 `sinh` polynomial (`Mathri.Sinh.shPoly64F`) is faithful on `[2^-26, 1/8]`
(`shPoly64_spec`): before the last rounding, `a + n` is within `2^-54·sinh a` of `sinh a`
(`sh_outer64`): the truncation after `a^9` is below `2^-55·a`, and the roundings of `n ≈ a³/6` cost
`u·a³ ≤ 2^-59·a`. The Horner part is that of the binary32 `sinh` (`Mathri.Sinh.sh_horner`).
-/
module

public import Mathri.Sinh.F64.SinhFn
import Mathri.Sinh.F32.Poly
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The rest: `m ≈ A³`, `n ≈ A³·Q`, against `s`; `A + n` within `2^-54·s`. -/
theorem sh_outer64 {U E A p2 m n q Q s : ℝ} (hU : U = 1 / 9007199254740992)
    (hA0 : 0 < A) (hA1 : A ≤ 1 / 8) (hE0 : 0 ≤ E) (hE : E ≤ A / 2 ^ 800)
    (ep : |p2 - A * A| ≤ U * |A * A| + E)
    (hQ : Q = 1 / 6 + A * A / 120 + (A * A) ^ 2 / 5040 + (A * A) ^ 3 / 362880)
    (hq : |q - Q| ≤ U / 3) (hq' : |q| ≤ 18 / 100)
    (em : |m - A * p2| ≤ U * |A * p2| + E)
    (en : |n - m * q| ≤ U * |m * q| + E)
    (hs : A ≤ s)
    (ht : |s - (A + A ^ 3 / 6 + A ^ 5 / 120 + A ^ 7 / 5040 + A ^ 9 / 362880)| ≤ A ^ 11 / 2 ^ 25) :
    |A + n - s| ≤ s / 2 ^ 54 := by
  subst hU
  have hX0 : 0 ≤ A * A := by positivity
  have hX1 : A * A ≤ 1 / 64 := by
    have := mul_le_mul_of_nonneg_left hA1 hA0.le
    linarith only [this, hA1]
  have ep' : |p2 - A * A| ≤ 1 / 9007199254740992 * (A * A) + E := by
    rwa [abs_of_nonneg hX0] at ep
  have hT0 : 0 ≤ A ^ 3 := by positivity
  have hT1 : A ^ 3 ≤ A / 64 := by
    have := mul_le_mul_of_nonneg_left hX1 hA0.le
    linarith only [this]
  have hAE : A * E ≤ 1 / 8 * E := mul_le_mul_of_nonneg_right hA1 hE0
  have hAa : |A| ≤ A := (abs_of_pos hA0).le
  have hA3a : |A ^ 3| ≤ A ^ 3 := (abs_of_nonneg hT0).le
  -- m
  have k1 := abs_le.1 (pm hAa ep')
  have hAp2 : |A * p2| ≤ 11 / 10 * A ^ 3 + E := by
    exact abs_le.2 ⟨by linarith only [k1.1, k1.2, hT0, hAE, hE0], by
      linarith only [k1.1, k1.2, hT0, hAE, hE0]⟩
  have hm : |m - A ^ 3| ≤ 21 / 10 * (1 / 9007199254740992) * A ^ 3 + 2 * E := by
    have a1 := abs_le.1 em
    exact abs_le.2 ⟨by linarith only [a1.1, a1.2, k1.1, k1.2, hAp2, hT0, hAE, hE0], by
      linarith only [a1.1, a1.2, k1.1, k1.2, hAp2, hT0, hAE, hE0]⟩
  have hmabs : |m| ≤ 11 / 10 * A ^ 3 + 2 * E := by
    have := abs_le_of_sub hm
    rw [abs_of_nonneg hT0] at this
    linarith only [this, hT0]
  -- n
  have k2 := pm hmabs hq'
  have k3 := abs_le.1 (pm hm hq')
  have k4 := abs_le.1 (pm hA3a hq)
  have hn : |n - A ^ 3 * Q| ≤ 1 / 9007199254740992 * A ^ 3 + 3 * E := by
    have a1 := abs_le.1 en
    exact abs_le.2 ⟨by linarith only [a1.1, a1.2, k2, k3.1, k3.2, k4.1, k4.2, hT0, hE0], by
      linarith only [a1.1, a1.2, k2, k3.1, k3.2, k4.1, k4.2, hT0, hE0]⟩
  -- the truncation
  have hA11 : A ^ 11 ≤ A / 2 ^ 30 := by
    have h10 : A ^ 10 ≤ (1 / 8) ^ 10 := pow_le_pow_left₀ hA0.le hA1 10
    have := mul_le_mul_of_nonneg_left h10 hA0.le
    have e : A * A ^ 10 = A ^ 11 := by ring
    rw [e] at this
    linarith only [this]
  have hP : A + A ^ 3 * Q = A + A ^ 3 / 6 + A ^ 5 / 120 + A ^ 7 / 5040 + A ^ 9 / 362880 := by
    rw [hQ]; ring
  have t1 := abs_le.1 ht
  have n1 := abs_le.1 hn
  exact abs_le.2 ⟨by linarith only [n1.1, n1.2, t1.1, t1.2, hP, hA11, hT0, hT1, hs, hE0, hE],
    by linarith only [n1.1, n1.2, t1.1, t1.2, hP, hA11, hT0, hT1, hs, hE0, hE]⟩

set_option maxRecDepth 10000 in
/-- The coefficients. -/
theorem shCoefs64 :
    (Fin64 (d64 wS3d) ∧ |val (d64 wS3d) - 1 / 6| ≤ 1 / 2 ^ 56) ∧
    (Fin64 (d64 wS5d) ∧ |val (d64 wS5d) - 1 / 120| ≤ 1 / 2 ^ 60) ∧
    (Fin64 (d64 wS7d) ∧ |val (d64 wS7d) - 1 / 5040| ≤ 1 / 2 ^ 66) ∧
    (Fin64 (d64 wS9d) ∧ |val (d64 wS9d) - 1 / 362880| ≤ 1 / 2 ^ 71) := by
  obtain ⟨f3, v3⟩ := of_decodes (w := wS3d) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := wS5d) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  obtain ⟨f7, v7⟩ := of_decodes (w := wS7d) (q := 3660068268593165 / 2 ^ 64) (by decide +kernel)
  obtain ⟨f9, v9⟩ := of_decodes (w := wS9d) (q := 1626697008263629 / 2 ^ 69) (by decide +kernel)
  refine ⟨⟨f3, ?_⟩, ⟨f5, ?_⟩, ⟨f7, ?_⟩, ⟨f9, ?_⟩⟩
  · rw [v3]; push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [v5]; push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [v7]; push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [v9]; push_cast; rw [abs_le]; constructor <;> norm_num

/-- **The polynomial** on `[2^-26, 1/8]` is within an ulp of `sinh a`. -/
theorem shPoly64_spec {a : Binary64} (ha : Fin64 a) (h0 : (2 : ℝ) ^ (-26 : ℤ) ≤ val a)
    (h1 : val a ≤ 1 / 8) :
    Fin64 (shPoly64F a) ∧ |val (shPoly64F a) - Real.sinh (val a)| ≤ ulp (Real.sinh (val a)) := by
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
  have hA : |val a| ≤ 1 / 8 := abs_le.2 ⟨by linarith only [hA0], h1⟩
  have hdef : shPoly64F a = a + (a * (a * a)) * (d64 wS3d + (a * a) * (d64 wS5d +
      (a * a) * (d64 wS7d + (a * a) * d64 wS9d))) := rfl
  obtain ⟨g2, e2, a2b⟩ := rn_mul ha ha hA hA (by norm_num)
  obtain ⟨g9, e9, a9⟩ := rn_mul g2 f9 a2b b9 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rn_add f7 g9 b7 a9 (by norm_num)
  obtain ⟨g7', e7', a7'⟩ := rn_mul g2 g7 a2b a7 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rn_add f5 g7' b5 a7' (by norm_num)
  obtain ⟨g5', e5', a5'⟩ := rn_mul g2 g5 a2b a5 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g5' b3 a5' (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul ha g2 hA a2b (by norm_num)
  obtain ⟨gn, en, an⟩ := rn_mul gm g3 am a3 (by norm_num)
  obtain ⟨gy, -, -⟩ := rn_add ha gn hA an (by norm_num)
  refine ⟨hdef ▸ gy, ?_⟩
  rw [hdef, add_val gy]
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hηA := sh_η_le (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  have hX0 : 0 ≤ val a * val a := mul_self_nonneg _
  have hX1 : val a * val a ≤ 1 / 64 :=
    (le_abs_self _).trans ((pm hA hA).trans (by norm_num))
  have ep' : |val (a * a) - val a * val a| ≤ u * (val a * val a) + η := by
    rwa [abs_of_nonneg hX0] at e2
  obtain ⟨hq, hq'⟩ := sh_horner u_eq η_le hX0 hX1 ep' r3 r5 r7 r9 e9 e7 e7' e5 e5' e3
  have hs := Real.self_le_sinh_iff.2 hA0.le
  have key := sh_outer64 u_eq hA0 h1 hη0 hηA e2 rfl hq hq' em en hs
    (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))
  apply faithful
  have hu := ulp_ge (Real.sinh (val a))
  rw [abs_of_pos (by linarith only [hs, hA0]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    at hu
  linarith only [key, hu]

end Mathri.Sinh
