/-
The polynomial fast path of the correctly rounded binary64 `sinh` (`Mathri.Sinh.shPolyCRF`): on
`[2^-26, 1/16]` the pair `(a, n)` of `p0`'s polynomial is within `2^-60·sinh a` of `sinh a`, with
`|n| ≤ 2^-5·sinh a` (`shCR_outer`, as `Mathri.Sinh.sh_outer64` with `a ≤ 1/16`: the truncation after
`a^9` is below `2^-65·a`, the roundings of `n ≈ a³/6` cost `u·a³ ≤ 2^-61·a`), so Ziv's test
(`Mathri.Sinh.shCR_ziv`) passes only on `RN(sinh a)` (`shPolyCR_spec`).
-/
import Mathri.Sinh.F64.CR.SinhFastFn
import Mathri.Sinh.F64.CR.SinhZiv
import Mathri.Sinh.F64.SinhPoly

namespace Mathri.Sinh

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (d64 eq_of_xor)

set_option exponentiation.threshold 2000

/-- The rest: `m ≈ A³`, `n ≈ A³·Q`, against `s`; `A + n` within `2^-60·s`, `|n| ≤ 2^-5·s`. -/
theorem shCR_outer {U E A p2 m n q Q s : ℝ} (hU : U = 1 / 9007199254740992)
    (hA0 : 0 < A) (hA1 : A ≤ 1 / 16) (hE0 : 0 ≤ E) (hE : E ≤ A / 2 ^ 800)
    (ep : |p2 - A * A| ≤ U * |A * A| + E)
    (hQ : Q = 1 / 6 + A * A / 120 + (A * A) ^ 2 / 5040 + (A * A) ^ 3 / 362880)
    (hq : |q - Q| ≤ U / 3) (hq' : |q| ≤ 18 / 100)
    (em : |m - A * p2| ≤ U * |A * p2| + E)
    (en : |n - m * q| ≤ U * |m * q| + E)
    (hs : A ≤ s)
    (ht : |s - (A + A ^ 3 / 6 + A ^ 5 / 120 + A ^ 7 / 5040 + A ^ 9 / 362880)| ≤ A ^ 11 / 2 ^ 25) :
    |A + n - s| ≤ s / 2 ^ 60 ∧ |n| ≤ s / 2 ^ 5 := by
  subst hU
  have hX0 : 0 ≤ A * A := by positivity
  have hX1 : A * A ≤ 1 / 256 := by
    have := mul_le_mul_of_nonneg_left hA1 hA0.le
    linarith only [this, hA1]
  have ep' : |p2 - A * A| ≤ 1 / 9007199254740992 * (A * A) + E := by
    rwa [abs_of_nonneg hX0] at ep
  have hT0 : 0 ≤ A ^ 3 := by positivity
  have hT1 : A ^ 3 ≤ A / 256 := by
    have := mul_le_mul_of_nonneg_left hX1 hA0.le
    linarith only [this]
  have hAE : A * E ≤ 1 / 16 * E := mul_le_mul_of_nonneg_right hA1 hE0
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
  have hA11 : A ^ 11 ≤ A / 2 ^ 40 := by
    have h10 : A ^ 10 ≤ (1 / 16) ^ 10 := pow_le_pow_left₀ hA0.le hA1 10
    have := mul_le_mul_of_nonneg_left h10 hA0.le
    have e : A * A ^ 10 = A ^ 11 := by ring
    rw [e] at this
    linarith only [this]
  have hP : A + A ^ 3 * Q = A + A ^ 3 / 6 + A ^ 5 / 120 + A ^ 7 / 5040 + A ^ 9 / 362880 := by
    rw [hQ]; ring
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ1 : Q ≤ 1 / 5 := by
    have h2 : (A * A) ^ 2 ≤ 1 := by nlinarith only [hX0, hX1]
    have h3 : (A * A) ^ 3 ≤ 1 := by nlinarith only [hX0, hX1, h2]
    rw [hQ]; linarith only [hX1, h2, h3]
  have hAQ : A ^ 3 * Q ≤ A ^ 3 / 5 := by nlinarith only [hT0, hQ1]
  have hAQ0 : 0 ≤ A ^ 3 * Q := mul_nonneg hT0 hQ0
  have t1 := abs_le.1 ht
  have n1 := abs_le.1 hn
  refine ⟨abs_le.2 ⟨by linarith only [n1.1, n1.2, t1.1, t1.2, hP, hA11, hT0, hT1, hs, hE0, hE],
    by linarith only [n1.1, n1.2, t1.1, t1.2, hP, hA11, hT0, hT1, hs, hE0, hE]⟩, ?_⟩
  exact abs_le.2 ⟨by linarith only [n1.1, hAQ0, hT1, hT0, hs, hE0, hE],
    by linarith only [n1.2, hAQ, hT1, hT0, hs, hE0, hE]⟩

/-- **The polynomial fast path** on `[2^-26, 1/16]`: the accurate path, or `RN(sinh a)`. -/
theorem shPolyCR_spec {acc : BitVec 64 → Binary64} {a : Binary64} (ha : Fin64 a)
    (h0 : (2 : ℝ) ^ (-26 : ℤ) ≤ val a) (h1 : val a ≤ 1 / 16) :
    shPolyCRF acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (shPolyCRF acc a) ∧ val (shPolyCRF acc a) = Model.roundAt fmt (Real.sinh (val a))) := by
  unfold shPolyCRF chZivF
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  right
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
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hηA := sh_η_le (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  have hX0 : 0 ≤ val a * val a := mul_self_nonneg _
  have hX1 : val a * val a ≤ 1 / 64 :=
    (le_abs_self _).trans ((pm hA hA).trans (by norm_num))
  have ep' : |val (a * a) - val a * val a| ≤ u * (val a * val a) + η := by
    rwa [abs_of_nonneg hX0] at e2
  obtain ⟨hq, hq'⟩ := sh_horner u_eq η_le hX0 hX1 ep' r3 r5 r7 r9 e9 e7 e7' e5 e5' e3
  have hs := Real.self_le_sinh_iff.2 hA0.le
  obtain ⟨key, kn⟩ := shCR_outer u_eq hA0 h1 hη0 hηA e2 rfl hq hq' em en hs
    (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))
  have ht := abs_le.1 (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))
  have hA9 : val a ^ 3 ≤ 1 ∧ val a ^ 5 ≤ 1 ∧ val a ^ 7 ≤ 1 ∧ val a ^ 9 ≤ 1 ∧ val a ^ 11 ≤ 1 := by
    have h1' : val a ≤ 1 := by linarith only [h1]
    exact ⟨pow_le_one₀ hA0.le h1', pow_le_one₀ hA0.le h1', pow_le_one₀ hA0.le h1',
      pow_le_one₀ hA0.le h1', pow_le_one₀ hA0.le h1'⟩
  obtain ⟨fE, vE⟩ := wE56_spec
  have h26 : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have hlow : 1 / 2 ^ 27 ≤ Real.sinh (val a) := by
    rw [h26] at h0; linarith only [hs, h0]
  exact shCR_ziv ha gn fE vE key (div_le_div_of_nonneg_left (by linarith only [hs, hA0])
      (by norm_num) (by norm_num)) kn
    hlow (by linarith only [ht.2, h1, hA9.1, hA9.2.1, hA9.2.2.1,
      hA9.2.2.2.1, hA9.2.2.2.2])
    (by rw [eq_of_xor hb])

end Mathri.Sinh
