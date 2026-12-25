/-
The polynomial and `h + l` of the FMA-free end of `log1p`'s fast path (`Mathri.Log1p.F64.NoFma.End`):

* `lfQN_spec`: the quintic with each FMA a product and a sum;
* `lpnHL_spec`: `h + l` against the result.
-/
module

public import Mathri.Log.F64.CR.NoFma.End
public import Mathri.Log1p.F64.DDEnd
import Mathri.F64.Exact
import Mathri.Log2.F64.Kernel

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.LFN (lfQN lfHLN)

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- `RN(RN(a·b) + c)` against `A·b + C`. -/
private theorem madd_ok {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {A B C : ℝ}
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (hA : A ≤ 1) (hB : B ≤ 1) (hC : C ≤ 2 ^ 11) :
    Fin64 (a * b + c) ∧ |val (a * b + c) - (val a * val b + val c)| ≤
      (2001 / 1000 * (A * B) + C) / 2 ^ 53 + 3 / 2 ^ 200 ∧
      |val (a * b + c)| ≤ (1 + 1 / 2 ^ 50) * (A * B + C) + 1 / 2 ^ 198 := by
  have hA0 := (abs_nonneg _).trans ha
  have hB0 := (abs_nonneg _).trans hb
  have hC0 := (abs_nonneg _).trans hc
  have hab : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA0
  have hAB : A * B ≤ 1 := by
    have := mul_le_mul hA hB hB0 (by norm_num); linarith only [this]
  have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  obtain ⟨f1, r1⟩ := lf_mul fa fb (by linarith only [hab, hAB])
  obtain ⟨e1, b1⟩ := r1.abs_le hab
  have h1 := abs_add_le (val (a * b)) (val c)
  obtain ⟨f2, r2⟩ := lf_add f1 fc (by linarith only [h1, b1, hAB, hc, hC])
  obtain ⟨e2, b2⟩ := r2.abs_le (X := A * B + A * B / 2 ^ 53 + 1 / 2 ^ 200 + C)
    (by linarith only [h1, b1, hc])
  refine ⟨f2, ?_, by linarith only [b2, hAB0, hC0]⟩
  have h2 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
  rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
    val (a * b + c) - (val a * val b + val c) by ring] at h2
  linarith only [h2, e1, e2, hAB0]

/-- A product of two approximations. -/
private theorem prod_close {W v2 b B' db Bb : ℝ} (hW0 : 0 ≤ W) (rv : Rnd v2 W) (hb : |b| ≤ Bb)
    (hd : |b - B'| ≤ db) : |v2 * b - W * B'| ≤ (W / 2 ^ 53 + 1 / 2 ^ 200) * Bb + W * db := by
  rw [Rnd, abs_of_nonneg hW0] at rv
  rw [show v2 * b - W * B' = (v2 - W) * b + W * (b - B') by ring]
  have h := abs_add_le ((v2 - W) * b) (W * (b - B'))
  rw [abs_mul, abs_mul, abs_of_nonneg hW0] at h
  have m1 := mul_le_mul rv hb (abs_nonneg _) (by positivity)
  have m2 := mul_le_mul_of_nonneg_left hd hW0
  linarith only [h, m1, m2]

/-- **The quintic without FMA.** -/
theorem lfQN_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v v2 : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) (fv2 : Fin64 v2) (rv2 : Rnd (val v2) (val v * val v)) :
    Fin64 (lfQN P v v2) ∧
      |val (lfQN P v v2) - quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 205 / 100 * (B : ℝ) / 2 ^ 53 ∧
      |val (lfQN P v v2)| ≤ 101 / 100 * (B : ℝ) := by
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have hv2 : |val v2| ≤ 11 / 10 / 2 ^ 14 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have lin : ∀ {x y : Binary64} {X Y : ℚ}, Fin64 x → Fin64 y → val x = X → val y = Y → |(X : ℝ)| ≤ B →
      |(Y : ℝ)| ≤ B → Fin64 (v * x + y) ∧
        |val (v * x + y) - (val v * X + Y)| ≤ 1012 / 1000 * B / 2 ^ 53 + 3 / 2 ^ 200 ∧
        |val (v * x + y)| ≤ 1006 / 1000 * B := by
    intro x y X Y fx fy hx hy hX hY
    obtain ⟨f, e, b⟩ := madd_ok (B := (B : ℝ)) (C := (B : ℝ)) fv fx fy hv (by rw [hx]; exact hX) (by rw [hy]; exact hY) (by norm_num)
      (by linarith only [hB1]) (by linarith only [hB1])
    rw [hx, hy] at e
    exact ⟨f, by linarith only [e, hB0], by linarith only [b, hB0]⟩
  obtain ⟨g1, e1, s1⟩ := lin f5 f4 w5 w4 b5 b4
  obtain ⟨g2, e2, s2⟩ := lin f3 f2 w3 w2 b3 b2
  obtain ⟨g3, e3, s3⟩ := lin f1 f0 w1 w0 b1 b0
  unfold lfQN
  set t1 := v * d64 P.p5 + d64 P.p4
  set t2 := v * d64 P.p3 + d64 P.p2
  set t3 := v * d64 P.p1 + d64 P.p0
  obtain ⟨g4, e4, s4⟩ := madd_ok fv2 g1 g2 hv2 s1 s2 (by norm_num) (by linarith only [hB1])
    (by linarith only [hB1])
  have c1 := prod_close hW0 rv2 s1 e1
  set u := v2 * t1 + t2
  have hu : |val u| ≤ 1007 / 1000 * B := by linarith only [s4, hB0]
  have eu : |val u - (val v * val v * (val v * p5 + p4) + (val v * p3 + p2))| ≤
      203 / 100 * B / 2 ^ 53 := by
    have h1 := abs_add_le (val u - (val v2 * val t1 + val t2))
      ((val v2 * val t1 - val v * val v * (val v * p5 + p4)) + (val t2 - (val v * p3 + p2)))
    have h2 := abs_add_le (val v2 * val t1 - val v * val v * (val v * p5 + p4))
      (val t2 - (val v * p3 + p2))
    rw [show val u - (val v2 * val t1 + val t2) +
      ((val v2 * val t1 - val v * val v * (val v * p5 + p4)) + (val t2 - (val v * p3 + p2))) =
      val u - (val v * val v * (val v * p5 + p4) + (val v * p3 + p2)) by ring] at h1
    have m1 := mul_le_mul_of_nonneg_right hW1 (by linarith only [hB0] : 0 ≤ 2018 / 1000 * (B : ℝ) / 2 ^ 53 + 3 / 2 ^ 200)
    linarith only [h1, h2, e4, c1, e2, m1, hB0]
  obtain ⟨g5, e5, s5⟩ := madd_ok fv2 g4 g3 hv2 hu s3 (by norm_num) (by linarith only [hB1])
    (by linarith only [hB1])
  have c2 := prod_close hW0 rv2 hu eu
  refine ⟨g5, ?_, by linarith only [s5, hB0]⟩
  have h1 := abs_add_le (val (v2 * u + t3) - (val v2 * val u + val t3))
    ((val v2 * val u - val v * val v * (val v * val v * (val v * p5 + p4) + (val v * p3 + p2))) +
      (val t3 - (val v * p1 + p0)))
  have h2 := abs_add_le
    (val v2 * val u - val v * val v * (val v * val v * (val v * p5 + p4) + (val v * p3 + p2)))
    (val t3 - (val v * p1 + p0))
  rw [show val (v2 * u + t3) - (val v2 * val u + val t3) +
    ((val v2 * val u - val v * val v * (val v * val v * (val v * p5 + p4) + (val v * p3 + p2))) +
      (val t3 - (val v * p1 + p0))) =
    val (v2 * u + t3) - quintR p0 p1 p2 p3 p4 p5 (val v) by unfold quintR; ring] at h1
  have m1 := mul_le_mul_of_nonneg_right hW1 (by linarith only [hB0] : 0 ≤ 3037 / 1000 * (B : ℝ) / 2 ^ 53)
  linarith only [h1, h2, e5, c2, e3, m1, hB0]

/-! ## `h + l` -/

/-- **The head and the tail** against the result. -/
theorem lpnHL_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) :
    Fin64 (v * v) ∧ Rnd (val (v * v)) (val v * val v) ∧ val v * val v ≤ 1 / 2 ^ 14 ∧
      Fin64 (lfHLN P v s t a).1 ∧ Rnd (val (lfHLN P v s t a).1) (val s + val t) ∧
      Fin64 (lfHLN P v s t a).2 ∧
      |val (lfHLN P v s t a).1 + val (lfHLN P v s t a).2 - Y| ≤
        (52 / 10 * (B : ℝ) + (φ + κ)) / 2 ^ 53 * (val v * val v) +
          145 / 100 / 2 ^ 70 * |val s + val t| ∧
      |val (lfHLN P v s t a).2| ≤ 103 / 100 * (B : ℝ) * (val v * val v) + |val s + val t| / 2 ^ 19 := by
  obtain ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, ht, hM0, ha, hY⟩ := H
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  push_cast at hB0 hB1
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lf_mul fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  have bv2 : |val (v * v)| ≤ val v * val v + val v * val v / 2 ^ 53 + 1 / 2 ^ 200 :=
    (rv2.abs_le (by rw [abs_of_nonneg hW0])).2
  obtain ⟨fh, fe1, he1⟩ := l64_f2s fs ft hsg hsb htb ht
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have rh : Rnd (val (s + t)) (val s + val t) := by rw [Rnd, add_val fh]; exact rn_err _
  obtain ⟨eh, -⟩ := rh.abs_le le_rfl
  have be1 : |val ((s - (s + t)) + t)| ≤ |val s + val t| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show val ((s - (s + t)) + t) = -(val (s + t) - (val s + val t)) by linarith only [he1], abs_neg]
    exact eh
  have b0 : |val ((s - (s + t)) + t) + val a| ≤ 101 / 100 * |val s + val t| / 2 ^ 20 := by
    have := abs_add_le (val ((s - (s + t)) + t)) (val a); linarith only [this, be1, ha, hM0]
  obtain ⟨fl0, rl0⟩ := lf_add fe1 fa (by linarith only [b0, hst])
  obtain ⟨d0, bl0⟩ := rl0.abs_le b0
  obtain ⟨fq, hqQ, hq⟩ := lfQN_spec hP fv hv fv2 rv2
  unfold lfHLN
  dsimp only
  set l0 := ((s - (s + t)) + t) + a
  set q := lfQN P v (v * v)
  obtain ⟨fl, el, bl⟩ := madd_ok fv2 fq fl0 bv2 hq bl0 (by linarith only [hW1]) (by linarith only [hB1])
    (by linarith only [hst])
  have hBW : 0 ≤ (B : ℝ) * (val v * val v) := mul_nonneg (by linarith only [hB0]) hW0
  have hG := hP.poly (val v) hv
  have c0 := prod_close hW0 rv2 hq hqQ
  refine ⟨fv2, rv2, hW1, fh, rh, fl, ?_, by linarith only [bl, hBW, hB0, hB1, hM0]⟩
  set Q := quintR p0 p1 p2 p3 p4 p5 (val v)
  set l := v * v * q + l0
  have e : val (s + t) + val l - Y = (val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q) + (val v * val v * Q - G (val v)) +
      (val l0 - (val ((s - (s + t)) + t) + val a)) +
      (val s + val t + val a + G (val v) - Y) := by linarith only [he1]
  rw [e]
  have a1 := abs_add_le ((val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q) + (val v * val v * Q - G (val v)) +
      (val l0 - (val ((s - (s + t)) + t) + val a))) (val s + val t + val a + G (val v) - Y)
  have a2 := abs_add_le ((val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q) + (val v * val v * Q - G (val v)))
      (val l0 - (val ((s - (s + t)) + t) + val a))
  have a3 := abs_add_le ((val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q)) (val v * val v * Q - G (val v))
  have a4 := abs_add_le (val l - (val (v * v) * val q + val l0))
      (val (v * v) * val q - val v * val v * Q)
  linarith only [a1, a2, a3, a4, el, c0, hG, d0, hY, hBW, hB0, hB1, hM0]

end Mathri.Log
