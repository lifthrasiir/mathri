/-
The polynomial fast path of the correctly rounded binary64 `sinh` (`Mathri.Sinh.shPolyCRF`): on
`[2^-26, 1/16]` the pair `(a, n)` of `p0`'s polynomial is within `(2^-53 + 2^-57)·a³ + 3η` of
`sinh a`, with `n ≥ (1/6 - 2^-53)·a³ - 3η` (`shCR_outer`, as `Mathri.Sinh.sh_outer64` with
`a ≤ 1/16`: the roundings of `n ≈ a³/6` cost `u·a³`, the truncation after `a^9` is below
`2^-57·a³`). The error is then below `0.85·2^-50·n`, so Ziv's test with the width `e = RN(n·2^-50)`
(`Mathri.Sinh.ziv_e`) passes only on `RN(sinh a)` (`shPolyCR_spec`): relative to `sinh a` the
width is about `2^-52.6·a²`, at most `2^-60.6`.
-/
module

public import Mathri.Sinh.F64.CR.SinhFastFn
public import Mathri.Sinh.F64.CR.Ziv
import Mathri.Sinh.F64.SinhPoly
import Mathri.Exp2.F64.CR.Fast
import Mathri.Real.Sinh
import Mathri.Sinh.F32.Poly

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (eq_of_xor)

set_option exponentiation.threshold 2000

/-- The rest: `m ≈ A³`, `n ≈ A³·Q`, against `s`; `A + n` within `(2^-53 + 2^-57)·A³ + 3E` of `s`,
and `n` from `(1/6 - 2^-53)·A³ - 3E` to `A³/4 + 3E`. -/
private theorem shCR_outer {U E A p2 m n q Q s : ℝ} (hU : U = 1 / 9007199254740992)
    (hA0 : 0 < A) (hA1 : A ≤ 1 / 16) (hE0 : 0 ≤ E)
    (ep : |p2 - A * A| ≤ U * |A * A| + E)
    (hQ : Q = 1 / 6 + A * A / 120 + (A * A) ^ 2 / 5040 + (A * A) ^ 3 / 362880)
    (hq : |q - Q| ≤ U / 3) (hq' : |q| ≤ 18 / 100)
    (em : |m - A * p2| ≤ U * |A * p2| + E)
    (en : |n - m * q| ≤ U * |m * q| + E)
    (ht : |s - (A + A ^ 3 / 6 + A ^ 5 / 120 + A ^ 7 / 5040 + A ^ 9 / 362880)| ≤ A ^ 11 / 2 ^ 25) :
    |A + n - s| ≤ A ^ 3 * (1 / 2 ^ 53 + 1 / 2 ^ 57) + 3 * E ∧
      A ^ 3 * (1 / 6 - 1 / 2 ^ 53) - 3 * E ≤ n ∧ n ≤ A ^ 3 / 4 + 3 * E := by
  subst hU
  have hX0 : 0 ≤ A * A := by positivity
  have hX1 : A * A ≤ 1 / 256 := by
    have := mul_le_mul_of_nonneg_left hA1 hA0.le
    linarith only [this, hA1]
  have ep' : |p2 - A * A| ≤ 1 / 9007199254740992 * (A * A) + E := by
    rwa [abs_of_nonneg hX0] at ep
  have hT0 : 0 ≤ A ^ 3 := by positivity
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
  have hA11 : A ^ 11 ≤ A ^ 3 / 2 ^ 32 := by
    have h8 : A ^ 8 ≤ (1 / 16) ^ 8 := pow_le_pow_left₀ hA0.le hA1 8
    have := mul_le_mul_of_nonneg_left h8 hT0
    have e : A ^ 3 * A ^ 8 = A ^ 11 := by ring
    rw [e] at this
    linarith only [this]
  have hP : A + A ^ 3 * Q = A + A ^ 3 / 6 + A ^ 5 / 120 + A ^ 7 / 5040 + A ^ 9 / 362880 := by
    rw [hQ]; ring
  have hQ0 : 1 / 6 ≤ Q := by
    have : 0 ≤ A * A / 120 + (A * A) ^ 2 / 5040 + (A * A) ^ 3 / 362880 := by positivity
    rw [hQ]; linarith only [this]
  have hQ1 : Q ≤ 1 / 5 := by
    have h2 : (A * A) ^ 2 ≤ 1 := by nlinarith only [hX0, hX1]
    have h3 : (A * A) ^ 3 ≤ 1 := by nlinarith only [hX0, hX1, h2]
    rw [hQ]; linarith only [hX1, h2, h3]
  have hAQ : A ^ 3 * Q ≤ A ^ 3 / 5 := by nlinarith only [hT0, hQ1]
  have hAQ0 : A ^ 3 / 6 ≤ A ^ 3 * Q := by nlinarith only [hT0, hQ0]
  have t1 := abs_le.1 ht
  have n1 := abs_le.1 hn
  refine ⟨abs_le.2 ⟨by linarith only [n1.1, n1.2, t1.1, t1.2, hP, hA11, hT0, hE0],
    by linarith only [n1.1, n1.2, t1.1, t1.2, hP, hA11, hT0, hE0]⟩, ?_, ?_⟩
  · linarith only [n1.1, hAQ0]
  · linarith only [n1.2, hAQ, hT0]

/-- **The polynomial fast path** on `[2^-26, 1/16]`: the accurate path, or `RN(sinh a)`. -/
theorem shPolyCR_spec {acc : BitVec 64 → Binary64} {a : Binary64} (ha : Fin64 a)
    (h0 : (2 : ℝ) ^ (-26 : ℤ) ≤ val a) (h1 : val a ≤ 1 / 16) :
    shPolyCRF acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (shPolyCRF acc a) ∧ val (shPolyCRF acc a) = Model.roundAt fmt (Real.sinh (val a))) := by
  unfold shPolyCRF zivEF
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
  exact ziv_e ha gn fe key (by linarith only [ve1, hn0, hηT, hT2, hA0, kn0])
    (by linarith only [ve2, hnb, abs_of_nonneg hn0, hηT, hT3])
    (by linarith only [hnb]) (by rw [abs_of_pos hA0]; linarith only [h1])
    (by rw [abs_of_nonneg hn0]
        linarith only [ve1, ve2, kn0, hηT, hT2, hA0, hT0, hn0, hη0, h0])
    (by rw [eq_of_xor hb])

end Mathri.Sinh
