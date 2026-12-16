/-
The polynomial `q` of the binary64 `log2_p26` and `log_p26` (`Mathri.Log2.F64.PnFn`):
`Q(w) = C1 + C2·w`, `q = fma(w, C2, C1)`, within `1u` of `Q(w)` for `|w| ≤ 1/255`, as an `LRQ`
(`lrq2`).
-/
module

public import Mathri.Log2.F64.PnFn
public import Mathri.Log2.F64.P1.Kernel

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `q` on `w` (`w2` unused). -/
def q2f (c1 c2 : Nat) (w _w2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (d64 c2) (d64 c1)

/-- `q`, on `[w2, w, …]`. -/
def q2IR (c1 c2 : Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .fma64 (v# 1) (.f64 c2) (.f64 c1)

theorem q2IR_eval (c1 c2 : Nat) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ)
    (w2 w : Binary64) :
    (q2IR c1 c2 (Γ := Γ)).evalP pool (.cons w2 (.cons w ρ)) = q2f c1 c2 w w2 := by
  simp only [q2IR, Exp.evalP, Env.get]
  rfl

/-- The coefficients' obligations: the words decode, and the bounds. -/
def q2OK (w1 w2 : Nat) (c1 c2 : ℚ) : Bool :=
  decodes w1 c1 && decodes w2 c2 && decide (|c1| ≤ 3 / 4) && decide (|c2| ≤ 1 / 2)

theorem q2_spec {w1 w2 : Nat} {c1 c2 : ℚ} (h : q2OK w1 w2 c1 c2 = true) (w ww : Binary64)
    (fw : Fin64 w) (_fww : Fin64 ww) (hw : |val w| ≤ 1 / 255)
    (_hww : |val ww - val w * val w| ≤ 1 / 2 ^ 53 * |val w * val w| + 1 / 2 ^ 1075) :
    Fin64 (q2f w1 w2 w ww) ∧
      |val (q2f w1 w2 w ww) - hornR ([c1, c2].map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 4 / 2 ^ 53 ∧
      |hornR ([c1, c2].map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 1 := by
  unfold q2OK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨d1, d2⟩, b1⟩, b2⟩ := h
  obtain ⟨f1, v1⟩ := F64.of_decodes d1
  obtain ⟨f2, v2⟩ := F64.of_decodes d2
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  have b1' := cast b1
  have b2' := cast b2
  push_cast at b1' b2'
  have hB : |val w * c2 + c1| ≤ 76 / 100 := by
    have := fma_bound hw b2' b1'; linarith only [this]
  obtain ⟨fq, eq, -⟩ := fma_step fw f2 f1 (B := 1) (by rw [v2, v1]; linarith only [hB])
    (by norm_num)
  rw [v1, v2] at eq
  simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero]
  have e : (c1 : ℝ) + val w * c2 = val w * c2 + c1 := by ring
  rw [e]
  refine ⟨fq, ?_, by linarith only [hB]⟩
  unfold q2f
  have h2 : (1 : ℝ) / 2 ^ 53 * |val w * c2 + c1| ≤ 1 / 2 ^ 53 * (76 / 100) :=
    mul_le_mul_of_nonneg_left hB (by norm_num)
  have h3 : (1 : ℝ) / 2 ^ 53 * (76 / 100) + 1 / 2 ^ 1075 ≤ 4 / 2 ^ 53 := by norm_num
  linarith only [eq, h2, h3]

/-- The `LRQ` of the coefficient words `w1`, `w2`. -/
def lrq2 (w1 w2 : Nat) (c1 c2 : ℚ) (h : q2OK w1 w2 c1 c2 = true) : LRQ where
  qf := q2f w1 w2
  qIR := q2IR w1 w2
  eval := fun pool _ ρ a b => q2IR_eval w1 w2 pool ρ a b
  Qc := [c1, c2]
  spec := q2_spec h

end Mathri.Log2
