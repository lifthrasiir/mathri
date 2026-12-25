/-
The FMA-free polynomial `q` of the binary64 `log2_p3` and `log_p3` (`Mathri.Log2.F64.P3.NoFma.Fn`):
`Q(w) = C1 + C2·w + C3·w² + C4·w³ + C5·w⁴` by Estrin's scheme as in `Mathri.Log2.F64.P3.Kernel`,
each product rounded before its sum,

    q = w4·C5 + (w2·(w·C4 + C3) + (w·C2 + C1)),   w4 = w2·w2,

within `3u` of `Q(w)` for `|w| ≤ 1/255` (`q5n_real`: each step within `u·|v| + 2^-60`), as an `LRQ`
(`lrq5n`) with the coefficients of `lrq5`.
-/
module

public import Mathri.Log2.F64.P3.Kernel
public import Mathri.Log2.F64.NoFma.Step

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `q` on `w` and `w2`. -/
def q5nf (c1 c2 c3 c4 c5 : Nat) (w w2 : Binary64) : Binary64 :=
  w2 * w2 * d64 c5 + (w2 * (w * d64 c4 + d64 c3) + (w * d64 c2 + d64 c1))

/-- `q`, on `[w2, w, …]`. -/
def q5nIR (c1 c2 c3 c4 c5 : Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- w4: [w2, w]
  .note (.rem "q = C1 + C2*w + C3*w^2 + C4*w^3 + C5*w^4 by Estrin's scheme, without FMA.") <|
  .let_ "w4" (.mul64 (v# 0) (v# 0))
  -- [w4, w2, w]
  (.add64 (.mul64 (v# 0) (.f64 c5))
    (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 2) (.f64 c4)) (.f64 c3)))
      (.add64 (.mul64 (v# 2) (.f64 c2)) (.f64 c1))))

theorem q5nIR_eval (c1 c2 c3 c4 c5 : Nat) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ)
    (w2 w : Binary64) :
    (q5nIR c1 c2 c3 c4 c5 (Γ := Γ)).evalP pool (.cons w2 (.cons w ρ)) = q5nf c1 c2 c3 c4 c5 w w2 := by
  simp only [q5nIR, Exp.evalP, Env.get]
  rfl

set_option maxHeartbeats 1000000 in
/-- **Estrin's scheme** on real numbers, each step within `u·|v| + η` with `η ≤ 2^-60`:
`q = RN(w4·C5 + b)`, `b = RN(w2·a2 + a1)`, `a1 = RN(w·C2 + C1)`, `a2 = RN(w·C4 + C3)`,
`w4 = RN(w2·w2)`. -/
theorem q5n_real {η w w2 w4 c1 c2 c3 c4 c5 a1 a2 b q : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 60)
    (hw : |w| ≤ 1 / 255)
    (hc1 : |c1| ≤ 3 / 4) (hc2 : |c2| ≤ 1 / 2) (hc3 : |c3| ≤ 3 / 8) (hc4 : |c4| ≤ 3 / 10)
    (hc5 : |c5| ≤ 1 / 4)
    (ha1 : |a1 - (w * c2 + c1)| ≤ 1 / 2 ^ 53 * |w * c2 + c1| + η)
    (ha2 : |a2 - (w * c4 + c3)| ≤ 1 / 2 ^ 53 * |w * c4 + c3| + η)
    (hw2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + η)
    (hw4 : |w4 - w2 * w2| ≤ 1 / 2 ^ 53 * |w2 * w2| + η)
    (hb : |b - (w2 * a2 + a1)| ≤ 1 / 2 ^ 53 * |w2 * a2 + a1| + η)
    (hq : |q - (w4 * c5 + b)| ≤ 1 / 2 ^ 53 * |w4 * c5 + b| + η) :
    |q - (c1 + w * (c2 + w * (c3 + w * (c4 + w * c5))))| ≤ 3 / 2 ^ 53 ∧
      |c1 + w * (c2 + w * (c3 + w * (c4 + w * c5)))| ≤ 1 := by
  have hw0 := abs_nonneg w
  have bwc : ∀ {c B : ℝ}, |c| ≤ B → |w * c| ≤ B / 255 := fun {c B} h => by
    rw [abs_mul]; have := mul_le_mul hw h (abs_nonneg _) (by norm_num); linarith only [this]
  have hA1 : |w * c2 + c1| ≤ 76 / 100 := by
    have := abs_add_le (w * c2) c1; have := bwc hc2; linarith
  have hA2 : |w * c4 + c3| ≤ 38 / 100 := by
    have := abs_add_le (w * c4) c3; have := bwc hc4; linarith
  have hww : |w * w| ≤ 1 / 255 ^ 2 := by
    rw [abs_mul]; have := mul_le_mul hw hw hw0 (by norm_num); linarith only [this]
  have e1 := rnd_abs (by norm_num) ha1 hA1
  have e2 := rnd_abs (by norm_num) ha2 hA2
  have ew2 := rnd_abs (by norm_num) hw2 hww
  have hW2 : |w2| ≤ 1 / 255 ^ 2 + 1 / 2 ^ 59 := by
    have := abs_sub_abs_le_abs_sub w2 (w * w)
    have : (1 : ℝ) / 2 ^ 53 * (1 / 255 ^ 2) + η ≤ 1 / 2 ^ 59 := by
      have : (1 : ℝ) / 2 ^ 53 * (1 / 255 ^ 2) + 1 / 2 ^ 60 ≤ 1 / 2 ^ 59 := by norm_num
      linarith only [this, hη]
    linarith
  have hW22 : |w2 * w2| ≤ 1 / 2 ^ 30 := by
    rw [abs_mul]
    have := mul_le_mul hW2 hW2 (abs_nonneg _) (by positivity)
    have h2 : (1 / 255 ^ 2 + 1 / 2 ^ 59 : ℝ) * (1 / 255 ^ 2 + 1 / 2 ^ 59) ≤ 1 / 2 ^ 30 := by norm_num
    linarith only [this, h2]
  have ew4 := rnd_abs (by norm_num) hw4 hW22
  -- `w4` against `w⁴`
  have ew4' : |w4 - w * w * (w * w)| ≤ 1 / 2 ^ 58 := by
    have hm := mul_close ew2 ew2 hww hW2
    have := abs_sub_le w4 (w2 * w2) (w * w * (w * w))
    have h1 : (1 / 2 ^ 53 * (1 / 255 ^ 2) + η) * (1 / 255 ^ 2 + 1 / 2 ^ 59) +
        1 / 255 ^ 2 * (1 / 2 ^ 53 * (1 / 255 ^ 2) + η) + (1 / 2 ^ 53 * (1 / 2 ^ 30) + η) ≤
          1 / 2 ^ 58 := by
      have h3 : (1 / 2 ^ 53 * (1 / 255 ^ 2) + 1 / 2 ^ 60 : ℝ) * (1 / 255 ^ 2 + 1 / 2 ^ 59) +
          1 / 255 ^ 2 * (1 / 2 ^ 53 * (1 / 255 ^ 2) + 1 / 2 ^ 60) +
            (1 / 2 ^ 53 * (1 / 2 ^ 30) + 1 / 2 ^ 60) ≤ 1 / 2 ^ 58 := by norm_num
      have h4 : (1 / 2 ^ 53 * (1 / 255 ^ 2) + η) * (1 / 255 ^ 2 + 1 / 2 ^ 59) ≤
          (1 / 2 ^ 53 * (1 / 255 ^ 2) + 1 / 2 ^ 60) * (1 / 255 ^ 2 + 1 / 2 ^ 59) :=
        mul_le_mul_of_nonneg_right (by linarith only [hη]) (by norm_num)
      have h5 : 1 / 255 ^ 2 * (1 / 2 ^ 53 * (1 / 255 ^ 2) + η) ≤
          1 / 255 ^ 2 * (1 / 2 ^ 53 * (1 / 255 ^ 2) + 1 / 2 ^ 60) :=
        mul_le_mul_of_nonneg_left (by linarith only [hη]) (by norm_num)
      linarith only [h3, h4, h5, hη]
    linarith only [this, ew4, hm, h1]
  -- `b`
  have ha2b : |a2| ≤ 39 / 100 := by
    have := abs_sub_abs_le_abs_sub a2 (w * c4 + c3)
    have : (1 : ℝ) / 2 ^ 53 * (38 / 100) + η ≤ 1 / 100 := by
      have : (1 : ℝ) / 2 ^ 53 * (38 / 100) + 1 / 2 ^ 60 ≤ 1 / 100 := by norm_num
      linarith only [this, hη]
    linarith
  have hA2w : |w2 * a2 - w * w * (w * c4 + c3)| ≤ (1 / 2 ^ 53 * (1 / 255 ^ 2) + η) * (39 / 100) +
      1 / 255 ^ 2 * (1 / 2 ^ 53 * (38 / 100) + η) := mul_close ew2 e2 hww ha2b
  have hBx : |w2 * a2 + a1 - (w * w * (w * c4 + c3) + (w * c2 + c1))| ≤
      (1 / 2 ^ 53 * (1 / 255 ^ 2) + η) * (39 / 100) + 1 / 255 ^ 2 * (1 / 2 ^ 53 * (38 / 100) + η) +
        (1 / 2 ^ 53 * (76 / 100) + η) := by
    have e : w2 * a2 + a1 - (w * w * (w * c4 + c3) + (w * c2 + c1)) =
        (w2 * a2 - w * w * (w * c4 + c3)) + (a1 - (w * c2 + c1)) := by ring
    rw [e]; have := abs_add_le (w2 * a2 - w * w * (w * c4 + c3)) (a1 - (w * c2 + c1))
    linarith only [this, hA2w, e1]
  have hB : |w * w * (w * c4 + c3) + (w * c2 + c1)| ≤ 761 / 1000 := by
    have := abs_add_le (w * w * (w * c4 + c3)) (w * c2 + c1)
    have h7 : |w * w * (w * c4 + c3)| ≤ 1 / 255 ^ 2 * (38 / 100) := by
      rw [abs_mul]; exact mul_le_mul hww hA2 (abs_nonneg _) (by norm_num)
    linarith only [this, h7, hA1]
  have hba : |w2 * a2 + a1| ≤ 762 / 1000 := by
    have := abs_sub_abs_le_abs_sub (w2 * a2 + a1) (w * w * (w * c4 + c3) + (w * c2 + c1))
    have : (1 / 2 ^ 53 * (1 / 255 ^ 2) + η) * (39 / 100) + 1 / 255 ^ 2 * (1 / 2 ^ 53 * (38 / 100) + η) +
        (1 / 2 ^ 53 * (76 / 100) + η) ≤ 1 / 1000 := by
      have h3 : (1 / 2 ^ 53 * (1 / 255 ^ 2) + 1 / 2 ^ 60 : ℝ) * (39 / 100) +
          1 / 255 ^ 2 * (1 / 2 ^ 53 * (38 / 100) + 1 / 2 ^ 60) +
            (1 / 2 ^ 53 * (76 / 100) + 1 / 2 ^ 60) ≤ 1 / 1000 := by norm_num
      linarith only [h3, hη, hη0]
    linarith
  have eb := rnd_abs (by norm_num) hb hba
  have eB : |b - (w * w * (w * c4 + c3) + (w * c2 + c1))| ≤ 153 / 100 / 2 ^ 53 + 5 * η := by
    have := abs_sub_le b (w2 * a2 + a1) (w * w * (w * c4 + c3) + (w * c2 + c1))
    linarith only [this, eb, hBx, hη0]
  have hbb : |b| ≤ 77 / 100 := by
    have := abs_sub_abs_le_abs_sub b (w * w * (w * c4 + c3) + (w * c2 + c1))
    have : (153 / 100 / 2 ^ 53 + 5 * η : ℝ) ≤ 1 / 1000 := by
      have : (153 / 100 / 2 ^ 53 + 5 * (1 / 2 ^ 60) : ℝ) ≤ 1 / 1000 := by norm_num
      linarith only [this, hη]
    linarith
  -- `q`
  set Q := c1 + w * (c2 + w * (c3 + w * (c4 + w * c5))) with hQd
  have eQ : Q = w * w * (w * w) * c5 + (w * w * (w * c4 + c3) + (w * c2 + c1)) := by rw [hQd]; ring
  have hW4e : |w * w * (w * w)| ≤ 1 / 255 ^ 4 := by
    rw [abs_mul]; have := mul_le_mul hww hww (abs_nonneg _) (by norm_num); linarith only [this]
  have hQx : |w4 * c5 + b - Q| ≤ 1 / 2 ^ 58 * (1 / 4) + (153 / 100 / 2 ^ 53 + 5 * η) := by
    rw [eQ]
    have e : w4 * c5 + b - (w * w * (w * w) * c5 + (w * w * (w * c4 + c3) + (w * c2 + c1))) =
        (w4 - w * w * (w * w)) * c5 + (b - (w * w * (w * c4 + c3) + (w * c2 + c1))) := by ring
    rw [e]
    have := abs_add_le ((w4 - w * w * (w * w)) * c5) (b - (w * w * (w * c4 + c3) + (w * c2 + c1)))
    have h1 : |(w4 - w * w * (w * w)) * c5| ≤ 1 / 2 ^ 58 * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul ew4' hc5 (abs_nonneg _) (by norm_num)
    linarith only [this, h1, eB]
  have hQ : |Q| ≤ 762 / 1000 := by
    rw [eQ]
    have := abs_add_le (w * w * (w * w) * c5) (w * w * (w * c4 + c3) + (w * c2 + c1))
    have h7 : |w * w * (w * w) * c5| ≤ 1 / 255 ^ 4 * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul hW4e hc5 (abs_nonneg _) (by norm_num)
    linarith only [this, h7, hB]
  have hqa : |w4 * c5 + b| ≤ 763 / 1000 := by
    have := abs_sub_abs_le_abs_sub (w4 * c5 + b) Q
    have : 1 / 2 ^ 58 * (1 / 4) + (153 / 100 / 2 ^ 53 + 5 * η : ℝ) ≤ 1 / 1000 := by
      have : 1 / 2 ^ 58 * (1 / 4) + (153 / 100 / 2 ^ 53 + 5 * (1 / 2 ^ 60) : ℝ) ≤ 1 / 1000 := by
        norm_num
      linarith only [this, hη]
    linarith
  have eq := rnd_abs (by norm_num) hq hqa
  refine ⟨?_, by linarith only [hQ]⟩
  have := abs_sub_le q (w4 * c5 + b) Q
  have h2 : 1 / 2 ^ 53 * (763 / 1000) + η + (1 / 2 ^ 58 * (1 / 4) + (153 / 100 / 2 ^ 53 + 5 * η)) ≤
      3 / 2 ^ 53 := by
    have : 1 / 2 ^ 53 * (763 / 1000) + 1 / 2 ^ 60 + (1 / 2 ^ 58 * (1 / 4) +
        (153 / 100 / 2 ^ 53 + 5 * (1 / 2 ^ 60))) ≤ (3 / 2 ^ 53 : ℝ) := by norm_num
    linarith only [this, hη]
  linarith only [this, eq, hQx, h2]

set_option maxHeartbeats 1000000 in
theorem q5n_spec {w1 w2 w3 w4 w5 : Nat} {c1 c2 c3 c4 c5 : ℚ}
    (h : q5OK w1 w2 w3 w4 w5 c1 c2 c3 c4 c5 = true) (w ww : Binary64) (fw : Fin64 w)
    (fww : Fin64 ww) (hw : |val w| ≤ 1 / 255)
    (hww : |val ww - val w * val w| ≤ 1 / 2 ^ 53 * |val w * val w| + 1 / 2 ^ 1075) :
    Fin64 (q5nf w1 w2 w3 w4 w5 w ww) ∧
      |val (q5nf w1 w2 w3 w4 w5 w ww) -
          hornR ([c1, c2, c3, c4, c5].map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 4 / 2 ^ 53 ∧
      |hornR ([c1, c2, c3, c4, c5].map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 1 := by
  unfold q5OK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := h
  obtain ⟨f1, v1⟩ := F64.of_decodes d1
  obtain ⟨f2, v2⟩ := F64.of_decodes d2
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨f4, v4⟩ := F64.of_decodes d4
  obtain ⟨f5, v5⟩ := F64.of_decodes d5
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  replace b1 := cast b1; replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4
  replace b5 := cast b5
  push_cast at b1 b2 b3 b4 b5
  have hwwb : |val ww| ≤ 1 / 60000 := by
    have := abs_sub_abs_le_abs_sub (val ww) (val w * val w)
    have h1 : |val w * val w| ≤ 1 / 255 ^ 2 := by
      rw [abs_mul]; have := mul_le_mul hw hw (abs_nonneg _) (by norm_num); linarith only [this]
    linarith only [this, hww, h1]
  have wk : ∀ {x X e : ℝ}, |x - X| ≤ 1 / 2 ^ 53 * |X| + e → e ≤ 1 / 2 ^ 60 →
      |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 60 := fun h he => by linarith only [h, he]
  -- a step `RN(RN(a·b) + c)` with `|a·b| ≤ 1/500`
  have st : ∀ {a b c : Binary64}, Fin64 a → Fin64 b → Fin64 c → |val a * val b| ≤ 1 / 500 →
      |val a * val b + val c| ≤ 1 → Fin64 (a * b + c) ∧
        |val (a * b + c) - (val a * val b + val c)| ≤
          1 / 2 ^ 53 * |val a * val b + val c| + 1 / 2 ^ 60 ∧
        |val (a * b + c)| ≤ |val a * val b + val c| + 1 / 2 ^ 52 := by
    intro a b c fa fb fc hab habc
    obtain ⟨f, e⟩ := mul_add_two fa fb fc (B := 1) (hab.trans (by norm_num)) habc (by norm_num)
    have e' : |val (a * b + c) - (val a * val b + val c)| ≤
        1 / 2 ^ 53 * |val a * val b + val c| + 1 / 2 ^ 60 := by
      have := mul_le_mul_of_nonneg_left hab (by norm_num : (0 : ℝ) ≤ 2 / 2 ^ 53)
      have h3 : (2 : ℝ) / 2 ^ 53 * (1 / 500) + 3 / 2 ^ 1075 ≤ 1 / 2 ^ 60 := by norm_num
      linarith only [e, this, h3]
    refine ⟨f, e', ?_⟩
    have := abs_sub_abs_le_abs_sub (val (a * b + c)) (val a * val b + val c)
    have h4 := mul_le_mul_of_nonneg_left habc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have h5 : (1 : ℝ) / 2 ^ 53 * 1 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [this, e', h4, h5]
  have bwc : ∀ {c : Binary64} {B : ℝ}, |val c| ≤ B → |val w * val c| ≤ B / 255 := fun {c B} h => by
    rw [abs_mul]; have := mul_le_mul hw h (abs_nonneg _) (by norm_num); linarith only [this]
  unfold q5nf
  -- `a1`, `a2`
  have hc2w : |val w * val (d64 w2)| ≤ 1 / 500 := by
    have := bwc (c := d64 w2) (B := 1 / 2) (by rw [v2]; exact b2); linarith only [this]
  have hc4w : |val w * val (d64 w4)| ≤ 1 / 500 := by
    have := bwc (c := d64 w4) (B := 3 / 10) (by rw [v4]; exact b4); linarith only [this]
  have hA1 : |val w * val (d64 w2) + val (d64 w1)| ≤ 76 / 100 := by
    rw [v2, v1]; have := fma_bound hw b2 b1; linarith only [this]
  have hA2 : |val w * val (d64 w4) + val (d64 w3)| ≤ 38 / 100 := by
    rw [v4, v3]; have := fma_bound hw b4 b3; linarith only [this]
  obtain ⟨fa1, ea1, ba1⟩ := st fw f2 f1 hc2w (hA1.trans (by norm_num))
  obtain ⟨fa2, ea2, ba2⟩ := st fw f4 f3 hc4w (hA2.trans (by norm_num))
  have h52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
  have ba1' : |val (w * d64 w2 + d64 w1)| ≤ 77 / 100 := by linarith only [ba1, hA1, h52]
  have ba2' : |val (w * d64 w4 + d64 w3)| ≤ 39 / 100 := by linarith only [ba2, hA2, h52]
  -- `b`
  have hwa2 : |val ww * val (w * d64 w4 + d64 w3)| ≤ 1 / 500 := by
    rw [abs_mul]; have := mul_le_mul hwwb ba2' (abs_nonneg _) (by norm_num); linarith only [this]
  have hB : |val ww * val (w * d64 w4 + d64 w3) + val (w * d64 w2 + d64 w1)| ≤ 1 := by
    have := abs_add_le (val ww * val (w * d64 w4 + d64 w3)) (val (w * d64 w2 + d64 w1))
    linarith only [this, hwa2, ba1']
  obtain ⟨fb, eb, bb⟩ := st fww fa2 fa1 hwa2 hB
  -- `w4`, `q`
  obtain ⟨fw4, ew4, bw4⟩ := mul_step fww fww (B := 1 / 60000 ^ 2) (by
    rw [abs_mul]; have := mul_le_mul hwwb hwwb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  have hw4b : |val (ww * ww)| ≤ 1 / 60000 := by
    have := abs_sub_abs_le_abs_sub (val (ww * ww)) (val ww * val ww)
    have h1 : |val ww * val ww| ≤ 1 / 60000 ^ 2 := by
      rw [abs_mul]; have := mul_le_mul hwwb hwwb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ew4, h1, h2]
  have hw4c : |val (ww * ww) * val (d64 w5)| ≤ 1 / 500 := by
    rw [abs_mul, v5]; have := mul_le_mul hw4b b5 (abs_nonneg _) (by norm_num); linarith only [this]
  have hbb : |val (ww * (w * d64 w4 + d64 w3) + (w * d64 w2 + d64 w1))| ≤ 9 / 10 := by
    have h1 := abs_add_le (val ww * val (w * d64 w4 + d64 w3)) (val (w * d64 w2 + d64 w1))
    linarith only [bb, h1, hwa2, ba1', h52]
  obtain ⟨fq, eq, -⟩ := st fw4 f5 fb hw4c (by
    have := abs_add_le (val (ww * ww) * val (d64 w5))
      (val (ww * (w * d64 w4 + d64 w3) + (w * d64 w2 + d64 w1)))
    linarith only [this, hw4c, hbb])
  rw [v1, v2, v3, v4, v5] at *
  obtain ⟨hqe, hQ⟩ := q5n_real (η := 1 / 2 ^ 60) (by norm_num) le_rfl hw b1 b2 b3 b4 b5 ea1 ea2
    (wk hww (by norm_num)) (wk ew4 (by norm_num)) eb eq
  simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero]
  exact ⟨fq, by linarith only [hqe], hQ⟩

/-- The `LRQ` of the coefficient words `w1 … w5`, without FMA. -/
def lrq5n (w1 w2 w3 w4 w5 : Nat) (c1 c2 c3 c4 c5 : ℚ)
    (h : q5OK w1 w2 w3 w4 w5 c1 c2 c3 c4 c5 = true) : LRQ where
  qf := q5nf w1 w2 w3 w4 w5
  qIR := q5nIR w1 w2 w3 w4 w5
  eval := fun pool _ ρ a b => q5nIR_eval w1 w2 w3 w4 w5 pool ρ a b
  Qc := [c1, c2, c3, c4, c5]
  spec := q5n_spec h

end Mathri.Log2
