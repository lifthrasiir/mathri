/-
The binary32 `sinh` polynomial with FMA in any rounding mode (`shPolyFmaM m`): Horner's scheme in
`a²` one FMA per step, and the last step `a³·q + a` one FMA,

    a2 = a·a,  q = fma(a2, fma(a2, fma(a2, S9, S7), S5), S3),  y = fma(a·a2, q, a)

On `[2^-149, 1/8]` it is finite and within `2^-51·sinh a` of `sinh a` (`shPolyFmaM_spec`), the bound
of the FMA-free `Mathri.Sinh.shPolyM_spec`. The bookkeeping is that of
`Mathri.Sinh.F32.AnyMode.Poly` (`sh_hornerM`, `sh_outerM`, copied here), with each product folded
into its FMA exact.
-/
module

public import Mathri.Sinh.F32.Poly
public import Mathri.F64.Mode
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The odd polynomial with FMA in the mode `m`. -/
def shPolyFmaM (m : Mode) (S : ShWords) (a : Binary64) : Binary64 :=
  let a2 := mul64M m a a
  fma64M m (mul64M m a a2)
    (fma64M m a2 (fma64M m a2 (fma64M m a2 (f64w S.wS9) (f64w S.wS7)) (f64w S.wS5)) (f64w S.wS3)) a

/-- The odd polynomial with FMA, in a context `[a, …]`. -/
def shPolyFmaIR (S : ShWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [a2, a, …]
  .note (.rem "sinh a ~ a + a^3*(S3 + a^2*(S5 + a^2*(S7 + a^2*S9))), for small a.") <|
    .let_ "a2" (.mul64 (v# 0) (v# 0))
  (.fma64 (.mul64 (v# 1) (v# 0))
    (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 S.wS9) (.f64 S.wS7)) (.f64 S.wS5))
      (.f64 S.wS3))
    (v# 1))

theorem shPolyFmaIR_evalM (m : Mode) (pool : Nat → Binary32) (S : ShWords) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (shPolyFmaIR S).evalM m pool (.cons a ρ) = shPolyFmaM m S a := by
  simp only [shPolyFmaIR, Exp.evalM, Env.get]
  rfl

/-- The Horner part: `q ≈ 1/6 + X/120 + X²/5040 + X³/362880` within `u/3`. -/
private theorem sh_hornerM {U X p2 t9 s7 t7 s5 t5 q c3 c5 c7 c9 E : ℝ} (hU : U = 1 / 4503599627370496)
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
  have hU0 : (0 : ℝ) ≤ 1 / 4503599627370496 := by norm_num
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
private theorem sh_outerM {U E A p2 m n y q Q s : ℝ} (hU : U = 1 / 4503599627370496)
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
  have hU0 : (0 : ℝ) ≤ 1 / 4503599627370496 := by norm_num
  have hX0 : 0 ≤ A * A := by positivity
  have hX1 : A * A ≤ 1 / 64 := by
    have := mul_le_mul_of_nonneg_left hA1 hA0.le
    linarith only [this, hA1]
  have ep' : |p2 - A * A| ≤ 1 / 4503599627370496 * (A * A) + E := by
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
  have hm : |m - A ^ 3| ≤ 21 / 10 * (1 / 4503599627370496) * A ^ 3 + 2 * E := by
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
  have hn : |n - A ^ 3 * Q| ≤ 1 / 4503599627370496 * A ^ 3 + 3 * E := by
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

/-- **The polynomial with FMA in any mode** on `[2^-149, 1/8]`: within `2^-51` of `sinh a`,
relatively. -/
theorem shPolyFmaM_spec (m : Mode) {S : ShWords} {c3 c5 c7 c9 : ℚ} (hI : ShPolyInst S c3 c5 c7 c9)
    {a : Binary64} (ha : Fin64 a) (h0 : (2 : ℝ) ^ (-149 : ℤ) ≤ val a) (h1 : val a ≤ 1 / 8) :
    Fin64 (shPolyFmaM m S a) ∧
      |val (shPolyFmaM m S a) - Real.sinh (val a)| ≤ 1 / 2 ^ 51 * Real.sinh (val a) := by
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
  obtain ⟨g2, e2, a2b⟩ := rm_mul m ha ha hA hA (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rm_fma m g2 f9 f7 a2b b9 b7 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rm_fma m g2 g7 f5 a2b a7 b5 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_fma m g2 g5 f3 a2b a5 b3 (by norm_num)
  obtain ⟨gm, em, am⟩ := rm_mul m ha g2 hA a2b (by norm_num)
  obtain ⟨gy, ey, -⟩ := rm_fma m gm g3 ha am a3 hA (by norm_num)
  refine ⟨gy, ?_⟩
  have hU : 2 * u = 1 / 4503599627370496 := by rw [u_eq]; norm_num
  have hη0 : 0 ≤ 2 * η := by unfold η; positivity
  have hηA : 2 * η ≤ val a / 2 ^ 800 := by
    have h1 : 2 * η ≤ (2 : ℝ) ^ (-149 : ℤ) / 2 ^ 800 := by unfold η; norm_num
    exact h1.trans (by gcongr)
  have hη2 : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num
  have hX0 : 0 ≤ val a * val a := mul_self_nonneg _
  have hX1 : val a * val a ≤ 1 / 64 :=
    (le_abs_self _).trans ((pm hA hA).trans (by norm_num))
  have ep' : |val (mul64M m a a) - val a * val a| ≤ 2 * u * (val a * val a) + 2 * η := by
    rwa [abs_of_nonneg hX0] at e2
  -- the products, exact inside their FMAs
  have hz : ∀ z : ℝ, |z - z| ≤ 2 * u * |z| + 2 * η := fun z => by
    rw [sub_self, abs_zero]; positivity
  have cm : ∀ {y p c : ℝ}, |y - (p + c)| ≤ 2 * u * |p + c| + 2 * η →
      |y - (c + p)| ≤ 2 * u * |c + p| + 2 * η := fun h => by rwa [add_comm]
  obtain ⟨hq, hq'⟩ := sh_hornerM hU hη2 hX0 hX1 ep' r3 r5 r7 r9 (hz _) (cm e7) (hz _) (cm e5)
    (hz _) (cm e3)
  have := sh_outerM hU hA0 h1 hη0 hηA e2 rfl hq hq' em (hz _) (cm ey)
    (Real.self_le_sinh_iff.2 hA0.le) (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))
  rw [hU] at this
  have e : (2 : ℝ) * (1 / 4503599627370496) = 1 / 2 ^ 51 := by norm_num
  rw [e] at this
  exact this

end Mathri.Sinh
