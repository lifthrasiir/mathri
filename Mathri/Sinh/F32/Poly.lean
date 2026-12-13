/-
The binary32 `sinh` polynomial (`Mathri.Sinh.shPolyF`) keeps its promise on `[2^-149, 1/8]`: it is
finite and within `2·u·sinh a` of `sinh a` (`shPoly_spec`). The roundings are bookkept on real
numbers: `sh_horner` for the Horner part, `sh_outer` for the rest.
-/
module

public import Mathri.Sinh.F32.Fn
public import Mathri.Real.Sinh
public import Mathri.Sin.F32.CR.Kernel

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A rounding of `w` with `|w| ≤ B`. -/
theorem sh_rnb {U E z w B : ℝ} (hU : 0 ≤ U) (h : |z - w| ≤ U * |w| + E) (hw : |w| ≤ B) :
    |z| ≤ B + U * B + E := by
  have h1 := abs_le_of_sub h
  have h2 := mul_le_mul_of_nonneg_left hw hU
  linarith only [h1, h2, hw]

/-- The Horner part: `q ≈ 1/6 + X/120 + X²/5040 + X³/362880` within `u/3`. -/
theorem sh_horner {U X p2 t9 s7 t7 s5 t5 q c3 c5 c7 c9 E : ℝ} (hU : U = 1 / 9007199254740992)
    (hE : E ≤ 1 / 2 ^ 200) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 64)
    (ep : |p2 - X| ≤ U * X + E)
    (r3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 56) (r5 : |c5 - 1 / 120| ≤ 1 / 2 ^ 60)
    (r7 : |c7 - 1 / 5040| ≤ 1 / 2 ^ 66) (r9 : |c9 - 1 / 362880| ≤ 1 / 2 ^ 71)
    (e9 : |t9 - p2 * c9| ≤ U * |p2 * c9| + E)
    (e7 : |s7 - (c7 + t9)| ≤ U * |c7 + t9| + E)
    (e7' : |t7 - p2 * s7| ≤ U * |p2 * s7| + E)
    (e5 : |s5 - (c5 + t7)| ≤ U * |c5 + t7| + E)
    (e5' : |t5 - p2 * s5| ≤ U * |p2 * s5| + E)
    (e3 : |q - (c3 + t5)| ≤ U * |c3 + t5| + E) :
    |q - (1 / 6 + X / 120 + X ^ 2 / 5040 + X ^ 3 / 362880)| ≤ U / 3 ∧ |q| ≤ 18 / 100 := by
  subst hU
  have hU0 : (0 : ℝ) ≤ 1 / 9007199254740992 := by norm_num
  have hXa : |X| ≤ 1 / 64 := abs_le.2 ⟨by linarith only [hX0], hX1⟩
  have hp2 : |p2| ≤ 1 / 63 := by
    obtain ⟨a, b⟩ := abs_le.1 ep
    exact abs_le.2 ⟨by linarith only [a, hX0, hE], by linarith only [b, hX1, hE]⟩
  have hc9 : |c9| ≤ 1 / 300000 := by
    obtain ⟨a, b⟩ := abs_le.1 r9
    exact abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
  have hc7 : |c7| ≤ 1 / 5000 := by
    obtain ⟨a, b⟩ := abs_le.1 r7
    exact abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
  have hc5 : |c5| ≤ 1 / 119 := by
    obtain ⟨a, b⟩ := abs_le.1 r5
    exact abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
  have hc3 : |c3| ≤ 17 / 100 := by
    obtain ⟨a, b⟩ := abs_le.1 r3
    exact abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
  -- magnitudes down the Horner chain
  have h9 : |p2 * c9| ≤ 1 / 10 ^ 7 := (pm hp2 hc9).trans (by norm_num)
  have ht9 : |t9| ≤ 2 / 10 ^ 7 := by
    have := sh_rnb hU0 e9 h9; linarith only [this, hE]
  have hz7 : |c7 + t9| ≤ 1 / 4900 :=
    (abs_add_le _ _).trans (by linarith only [hc7, ht9])
  have hs7 : |s7| ≤ 1 / 4800 := by
    have := sh_rnb hU0 e7 hz7; linarith only [this, hE]
  have h7 : |p2 * s7| ≤ 1 / 10 ^ 5 := (pm hp2 hs7).trans (by norm_num)
  have ht7 : |t7| ≤ 2 / 10 ^ 5 := by
    have := sh_rnb hU0 e7' h7; linarith only [this, hE]
  have hz5 : |c5 + t7| ≤ 1 / 118 :=
    (abs_add_le _ _).trans (by linarith only [hc5, ht7])
  have hs5 : |s5| ≤ 1 / 117 := by
    have := sh_rnb hU0 e5 hz5; linarith only [this, hE]
  have h5 : |p2 * s5| ≤ 1 / 7000 := (pm hp2 hs5).trans (by norm_num)
  have ht5 : |t5| ≤ 1 / 3000 := by
    have := sh_rnb hU0 e5' h5; linarith only [this, hE]
  have hz3 : |c3 + t5| ≤ 171 / 1000 :=
    (abs_add_le _ _).trans (by linarith only [hc3, ht5])
  have hq : |q| ≤ 18 / 100 := by
    have := sh_rnb hU0 e3 hz3; linarith only [this, hE]
  -- errors down the Horner chain
  have hD7 : |s7 - (1 / 5040 + X / 362880)| ≤ 1 / 10 ^ 19 := by
    have a1 := abs_le.1 e7
    have a2 := abs_le.1 r7
    have a3 := abs_le.1 e9
    have a4 := abs_le.1 (pm ep hc9)
    have a5 := abs_le.1 (pm hXa r9)
    exact abs_le.2 ⟨by linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
        hz7, h9, hX0, hX1, hE], by
      linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
        hz7, h9, hX0, hX1, hE]⟩
  have hD5 : |s5 - (1 / 120 + X / 5040 + X ^ 2 / 362880)| ≤ 1 / 10 ^ 17 := by
    have a1 := abs_le.1 e5
    have a2 := abs_le.1 r5
    have a3 := abs_le.1 e7'
    have a4 := abs_le.1 (pm ep hs7)
    have a5 := abs_le.1 (pm hXa hD7)
    exact abs_le.2 ⟨by linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
        hz5, h7, hX0, hX1, hE], by
      linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
        hz5, h7, hX0, hX1, hE]⟩
  refine ⟨?_, hq⟩
  have a1 := abs_le.1 e3
  have a2 := abs_le.1 r3
  have a3 := abs_le.1 e5'
  have a4 := abs_le.1 (pm ep hs5)
  have a5 := abs_le.1 (pm hXa hD5)
  exact abs_le.2 ⟨by linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
      hz3, h5, hX0, hX1, hE], by
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2,
      hz3, h5, hX0, hX1, hE]⟩

/-- The rest: `m ≈ A³`, `n ≈ A³·Q`, `y ≈ A + n`, against the Taylor polynomial of `s`. -/
private theorem sh_outer {U E A p2 m n y q Q s : ℝ} (hU : U = 1 / 9007199254740992)
    (hA0 : 0 < A) (hA1 : A ≤ 1 / 8) (hE0 : 0 ≤ E) (hE : E ≤ A / 2 ^ 800)
    (ep : |p2 - A * A| ≤ U * |A * A| + E)
    (hQ : Q = 1 / 6 + A * A / 120 + (A * A) ^ 2 / 5040 + (A * A) ^ 3 / 362880)
    (hq : |q - Q| ≤ U / 3) (hq' : |q| ≤ 18 / 100)
    (em : |m - A * p2| ≤ U * |A * p2| + E)
    (en : |n - m * q| ≤ U * |m * q| + E)
    (ey : |y - (A + n)| ≤ U * |A + n| + E)
    (hs : A ≤ s)
    (ht : |s - (A + A ^ 3 / 6 + A ^ 5 / 120 + A ^ 7 / 5040 + A ^ 9 / 362880)| ≤ A ^ 11 / 2 ^ 25) :
    |y - s| ≤ 2 * U * s := by
  subst hU
  have hU0 : (0 : ℝ) ≤ 1 / 9007199254740992 := by norm_num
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
  have hQa : |Q| ≤ 19 / 100 := by
    have a1 := abs_le.1 hq
    have a2 := abs_le.1 hq'
    exact abs_le.2 ⟨by linarith only [a1.1, a1.2, a2.1, a2.2], by
      linarith only [a1.1, a1.2, a2.1, a2.2]⟩
  have k5 := pm hA3a hQa
  have hnabs : |n| ≤ 1 / 4 * A ^ 3 + 3 * E := by
    have h1 := abs_le_of_sub hn
    linarith only [h1, k5, hT0, hE0]
  have hAn : |A + n| ≤ 11 / 10 * A + 3 * E := by
    have h1 := abs_add_le A n
    rw [abs_of_pos hA0] at h1
    linarith only [h1, hnabs, hT1, hA0]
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
  have a1 := abs_le.1 ey
  have n1 := abs_le.1 hn
  exact abs_le.2 ⟨by
      linarith only [a1.1, a1.2, n1.1, n1.2, hAn, t1.1, t1.2, hP, hA11, hT0, hT1, hs, hE0, hE],
    by linarith only [a1.1, a1.2, n1.1, n1.2, hAn, t1.1, t1.2, hP, hA11, hT0, hT1, hs, hE0, hE]⟩

/-- The obligations on the coefficient words, with their values `c3 … c9`. -/
structure ShPolyInst (S : ShWords) (c3 c5 c7 c9 : ℚ) : Prop where
  dec : (decodes S.wS3 c3 && decodes S.wS5 c5 && decodes S.wS7 c7 && decodes S.wS9 c9) = true
  bnd : |c3 - 1 / 6| ≤ 1 / 2 ^ 56 ∧ |c5 - 1 / 120| ≤ 1 / 2 ^ 60 ∧ |c7 - 1 / 5040| ≤ 1 / 2 ^ 66 ∧
    |c9 - 1 / 362880| ≤ 1 / 2 ^ 71

theorem sh_cast {q c : ℚ} {b : ℚ} (h : |q - c| ≤ b) : |(q : ℝ) - c| ≤ b := by
  rw [← Rat.cast_sub, ← Rat.cast_abs]; exact_mod_cast h

/-- `η ≤ a / 2^800` for `a ≥ 2^-149`. -/
theorem sh_η_le {x : ℝ} (h : (2 : ℝ) ^ (-149 : ℤ) ≤ x) : η ≤ x / 2 ^ 800 := by
  have h1 : η ≤ (2 : ℝ) ^ (-149 : ℤ) / 2 ^ 800 := by unfold η; norm_num
  exact h1.trans (by gcongr)

/-- **The polynomial** on `[2^-149, 1/8]`: within `2·u` of `sinh a`, relatively. -/
theorem shPoly_spec {S : ShWords} {c3 c5 c7 c9 : ℚ} (hI : ShPolyInst S c3 c5 c7 c9) {a : Binary64}
    (ha : Fin64 a) (h0 : (2 : ℝ) ^ (-149 : ℤ) ≤ val a) (h1 : val a ≤ 1 / 8) :
    Fin64 (shPolyF S a) ∧ |val (shPolyF S a) - Real.sinh (val a)| ≤ 2 * u * Real.sinh (val a) := by
  obtain ⟨hb3, hb5, hb7, hb9⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d3, d5⟩, d7⟩, d9⟩ := hdec
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f7, v7⟩ := of_decodes d7
  obtain ⟨f9, v9⟩ := of_decodes d9
  have r3 : |val (f64w S.wS3) - 1 / 6| ≤ 1 / 2 ^ 56 := by
    rw [v3]; have := sh_cast hb3; push_cast at this; exact this
  have r5 : |val (f64w S.wS5) - 1 / 120| ≤ 1 / 2 ^ 60 := by
    rw [v5]; have := sh_cast hb5; push_cast at this; exact this
  have r7 : |val (f64w S.wS7) - 1 / 5040| ≤ 1 / 2 ^ 66 := by
    rw [v7]; have := sh_cast hb7; push_cast at this; exact this
  have r9 : |val (f64w S.wS9) - 1 / 362880| ≤ 1 / 2 ^ 71 := by
    rw [v9]; have := sh_cast hb9; push_cast at this; exact this
  have b3 : |val (f64w S.wS3)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r3; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have b5 : |val (f64w S.wS5)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r5; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have b7 : |val (f64w S.wS7)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r7; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have b9 : |val (f64w S.wS9)| ≤ 1 := by
    obtain ⟨l, r⟩ := abs_le.1 r9; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hA0 : 0 < val a := lt_of_lt_of_le (zpow_pos (by norm_num) _) h0
  have hA : |val a| ≤ 1 / 8 := abs_le.2 ⟨by linarith only [hA0], h1⟩
  have hdef : shPolyF S a = a + (a * (a * a)) * (f64w S.wS3 + (a * a) * (f64w S.wS5 +
      (a * a) * (f64w S.wS7 + (a * a) * f64w S.wS9))) := rfl
  obtain ⟨g2, e2, a2b⟩ := rn_mul ha ha hA hA (by norm_num)
  obtain ⟨g9, e9, a9⟩ := rn_mul g2 f9 a2b b9 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rn_add f7 g9 b7 a9 (by norm_num)
  obtain ⟨g7', e7', a7'⟩ := rn_mul g2 g7 a2b a7 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rn_add f5 g7' b5 a7' (by norm_num)
  obtain ⟨g5', e5', a5'⟩ := rn_mul g2 g5 a2b a5 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g5' b3 a5' (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul ha g2 hA a2b (by norm_num)
  obtain ⟨gn, en, an⟩ := rn_mul gm g3 am a3 (by norm_num)
  obtain ⟨gy, ey, -⟩ := rn_add ha gn hA an (by norm_num)
  refine ⟨hdef ▸ gy, ?_⟩
  rw [hdef]
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hηA := sh_η_le h0
  have hX0 : 0 ≤ val a * val a := mul_self_nonneg _
  have hX1 : val a * val a ≤ 1 / 64 :=
    (le_abs_self _).trans ((pm hA hA).trans (by norm_num))
  have ep' : |val (a * a) - val a * val a| ≤ u * (val a * val a) + η := by
    rwa [abs_of_nonneg hX0] at e2
  obtain ⟨hq, hq'⟩ := sh_horner u_eq η_le hX0 hX1 ep' r3 r5 r7 r9 e9 e7 e7' e5 e5' e3
  refine sh_outer u_eq hA0 h1 hη0 hηA e2 rfl hq hq' em en ey
    (Real.self_le_sinh_iff.2 hA0.le) (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))

end Mathri.Sinh
