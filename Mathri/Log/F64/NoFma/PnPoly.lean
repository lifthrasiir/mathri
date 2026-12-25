/-
The polynomial of the binary64 `p3` without FMA: `q(w) = C1 + C2·w + w2·(C3 + C4·w)`
(`Mathri.Log.lrq4` with FMA), each FMA a product and a sum (`lrq4n`).
-/
module

public import Mathri.Log.F64.PnPoly
public import Mathri.Log2.F64.NoFma.Step
import Mathri.Log2.F64.P1.Kernel

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `q` on `w` and `w2`. -/
def q4nf (c1 c2 c3 c4 : Nat) (w w2 : Binary64) : Binary64 :=
  w2 * (w * d64 c4 + d64 c3) + (w * d64 c2 + d64 c1)

/-- `q`, on `[w2, w, …]`. -/
def q4nIR (c1 c2 c3 c4 : Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 1) (.f64 c4)) (.f64 c3)))
    (.add64 (.mul64 (v# 1) (.f64 c2)) (.f64 c1))

theorem q4nIR_eval (c1 c2 c3 c4 : Nat) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ)
    (w2 w : Binary64) :
    (q4nIR c1 c2 c3 c4 (Γ := Γ)).evalP pool (.cons w2 (.cons w ρ)) = q4nf c1 c2 c3 c4 w w2 := by
  simp only [q4nIR, Exp.evalP, Env.get]
  rfl

theorem q4n_spec {w1 w2 w3 w4 : Nat} {c1 c2 c3 c4 : ℚ} (h : q4OK w1 w2 w3 w4 c1 c2 c3 c4 = true)
    (w ww : Binary64) (fw : Fin64 w) (fww : Fin64 ww) (hw : |val w| ≤ 1 / 255)
    (hww : |val ww - val w * val w| ≤ 1 / 2 ^ 53 * |val w * val w| + 1 / 2 ^ 1075) :
    Fin64 (q4nf w1 w2 w3 w4 w ww) ∧
      |val (q4nf w1 w2 w3 w4 w ww) - hornR ([c1, c2, c3, c4].map (fun q : ℚ => (q : ℝ))) (val w)| ≤
        4 / 2 ^ 53 ∧
      |hornR ([c1, c2, c3, c4].map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 1 := by
  unfold q4OK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
  obtain ⟨f1, v1⟩ := F64.of_decodes d1
  obtain ⟨f2, v2⟩ := F64.of_decodes d2
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨f4, v4⟩ := F64.of_decodes d4
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  replace b1 := cast b1; replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4
  push_cast at b1 b2 b3 b4
  have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
  have hB1 : |val w * c2 + c1| ≤ 76 / 100 := by
    have := fma_bound hw b2 b1; linarith only [this]
  have hB2 : |val w * c4 + c3| ≤ 51 / 100 := by
    have := fma_bound hw b4 b3; linarith only [this]
  have hW : |val w * val w| ≤ 1 / 2 ^ 15 := by
    rw [abs_mul]; have := mul_le_mul hw hw (abs_nonneg _) (by norm_num); linarith only [this]
  have eww := rnd_abs (by norm_num) hww hW
  have hWW : |val ww| ≤ 1 / 2 ^ 14 := by
    have := abs_sub_abs_le_abs_sub (val ww) (val w * val w); linarith only [this, eww, hW, hη]
  have hp : ∀ {c : ℝ}, |c| ≤ 1 / 2 → |val w * c| ≤ 1 / 500 := fun h => by
    rw [abs_mul]; have := mul_le_mul hw h (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fa1, ea1⟩ := mul_add_two fw f2 f1 (B := 1) (by rw [v2]; linarith only [hp b2])
    (by rw [v2, v1]; linarith only [hB1]) (by norm_num)
  obtain ⟨fa2, ea2⟩ := mul_add_two fw f4 f3 (B := 1) (by rw [v4]; linarith only [hp b4])
    (by rw [v4, v3]; linarith only [hB2]) (by norm_num)
  rw [v2, v1] at ea1
  rw [v4, v3] at ea2
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by norm_num
  have e3e : (3 : ℝ) / 2 ^ 1075 = 3 * (1 / 2 ^ 1075) := by ring
  rw [e3e] at ea1 ea2
  have e1 : |val (w * d64 w2 + d64 w1) - (val w * c2 + c1)| ≤ 1 / 2 ^ 53 * (77 / 100) + 3 * (1 / 2 ^ 1075) := by
    linarith only [ea1, hB1, hp b2]
  have e2 : |val (w * d64 w4 + d64 w3) - (val w * c4 + c3)| ≤ 1 / 2 ^ 53 * (52 / 100) + 3 * (1 / 2 ^ 1075) := by
    linarith only [ea2, hB2, hp b4]
  unfold q4nf
  set a1 := w * d64 w2 + d64 w1
  set a2 := w * d64 w4 + d64 w3
  have ba1 : |val a1| ≤ 77 / 100 := by
    have := abs_sub_abs_le_abs_sub (val a1) (val w * c2 + c1); linarith only [this, e1, hB1, hη]
  have ba2 : |val a2| ≤ 52 / 100 := by
    have := abs_sub_abs_le_abs_sub (val a2) (val w * c4 + c3); linarith only [this, e2, hB2, hη]
  have hbq := fma_bound hWW ba2 ba1
  have hbp : |val ww * val a2| ≤ 1 / 2 ^ 14 * (52 / 100) := by
    rw [abs_mul]; exact mul_le_mul hWW ba2 (abs_nonneg _) (by norm_num)
  obtain ⟨fq, eq⟩ := mul_add_two fww fa2 fa1 (B := 1) (by linarith only [hbp])
    (by linarith only [hbq]) (by norm_num)
  rw [e3e] at eq
  have e3 : |val (ww * a2 + a1) - (val ww * val a2 + val a1)| ≤ 1 / 2 ^ 53 * (78 / 100) + 3 * (1 / 2 ^ 1075) := by
    linarith only [eq, hbq, hbp]
  have e4 := mul_close eww e2 hW ba2
  simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero]
  have e : (c1 : ℝ) + val w * (c2 + val w * (c3 + val w * c4)) =
      val w * val w * (val w * c4 + c3) + (val w * c2 + c1) := by ring
  rw [e]
  have hm : |val w * val w * (val w * c4 + c3)| ≤ 1 / 2 ^ 15 * (51 / 100) := by
    rw [abs_mul]; exact mul_le_mul hW hB2 (abs_nonneg _) (by norm_num)
  refine ⟨fq, ?_, by
    have := abs_add_le (val w * val w * (val w * c4 + c3)) (val w * c2 + c1)
    linarith only [this, hm, hB1]⟩
  have t1 := abs_add_le (val (ww * a2 + a1) - (val ww * val a2 + val a1))
    ((val ww * val a2 - val w * val w * (val w * c4 + c3)) + (val a1 - (val w * c2 + c1)))
  have t2 := abs_add_le (val ww * val a2 - val w * val w * (val w * c4 + c3))
    (val a1 - (val w * c2 + c1))
  rw [show val (ww * a2 + a1) - (val ww * val a2 + val a1) +
      ((val ww * val a2 - val w * val w * (val w * c4 + c3)) + (val a1 - (val w * c2 + c1))) =
      val (ww * a2 + a1) -
        (val w * val w * (val w * c4 + c3) + (val w * c2 + c1)) by ring] at t1
  linarith only [t1, t2, e1, e3, e4, hη]

/-- The `LRQ` of the coefficient words `w1 … w4`, without FMA. -/
def lrq4n (w1 w2 w3 w4 : Nat) (c1 c2 c3 c4 : ℚ) (h : q4OK w1 w2 w3 w4 c1 c2 c3 c4 = true) : LRQ where
  qf := q4nf w1 w2 w3 w4
  qIR := q4nIR w1 w2 w3 w4
  eval := fun pool _ ρ a b => q4nIR_eval w1 w2 w3 w4 pool ρ a b
  Qc := [c1, c2, c3, c4]
  spec := q4n_spec h

end Mathri.Log
