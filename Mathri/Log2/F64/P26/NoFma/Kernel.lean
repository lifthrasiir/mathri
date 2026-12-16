/-
The FMA-free polynomial `q` of the binary64 `log2_p26` and `log_p26`
(`Mathri.Log2.F64.P26.NoFma.Fn`): `q = w·C2 + C1`, the product rounded before its sum, within `1u`
of `Q(w) = C1 + C2·w` for `|w| ≤ 1/255`, as an `LRQ` (`lrq2n`) with the coefficients of `lrq2`;
and a product rounded before its sum, in general (`mul_add_two`).
-/
module

public import Mathri.Log2.F64.P26.Kernel

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A product rounded before its sum, both below `B ≤ 1500`: within `2u·|a·b| + u·|a·b + c| + 3η`
of `a·b + c`. -/
theorem mul_add_two {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hB' : |val a * val b + val c| ≤ B) (hB1 : B ≤ 1500) :
    Fin64 (a * b + c) ∧
      |val (a * b + c) - (val a * val b + val c)| ≤
        2 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 53 * |val a * val b + val c| + 3 / 2 ^ 1075 := by
  obtain ⟨fm, em, -⟩ := mul_step fa fb hB (by linarith only [hB1])
  have h0 := abs_nonneg (val a * val b)
  have h1 : |val (a * b) + val c| ≤ |val a * val b + val c| + |val (a * b) - val a * val b| := by
    have := abs_add_le (val a * val b + val c) (val (a * b) - val a * val b)
    rwa [show val a * val b + val c + (val (a * b) - val a * val b) = val (a * b) + val c by ring]
      at this
  have f := add_fin fm fc (big4096 (by linarith only [h1, em, hB, hB', hB1, h0]))
  have es := rn64 (val (a * b) + val c)
  rw [← add_val f] at es
  refine ⟨f, ?_⟩
  have e : val (a * b + c) - (val a * val b + val c) =
      (val (a * b + c) - (val (a * b) + val c)) + (val (a * b) - val a * val b) := by ring
  rw [e]
  have h2 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
  have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [es, em, h2, h3, h0]

/-- `q` on `w` (`w2` unused). -/
def q2nf (c1 c2 : Nat) (w _w2 : Binary64) : Binary64 :=
  w * d64 c2 + d64 c1

/-- `q`, on `[w2, w, …]`. -/
def q2nIR (c1 c2 : Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .add64 (.mul64 (v# 1) (.f64 c2)) (.f64 c1)

theorem q2nIR_eval (c1 c2 : Nat) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ)
    (w2 w : Binary64) :
    (q2nIR c1 c2 (Γ := Γ)).evalP pool (.cons w2 (.cons w ρ)) = q2nf c1 c2 w w2 := by
  simp only [q2nIR, Exp.evalP, Env.get]
  rfl

theorem q2n_spec {w1 w2 : Nat} {c1 c2 : ℚ} (h : q2OK w1 w2 c1 c2 = true) (w ww : Binary64)
    (fw : Fin64 w) (_fww : Fin64 ww) (hw : |val w| ≤ 1 / 255)
    (_hww : |val ww - val w * val w| ≤ 1 / 2 ^ 53 * |val w * val w| + 1 / 2 ^ 1075) :
    Fin64 (q2nf w1 w2 w ww) ∧
      |val (q2nf w1 w2 w ww) - hornR ([c1, c2].map (fun q : ℚ => (q : ℝ))) (val w)| ≤ 4 / 2 ^ 53 ∧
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
  have hw2 : |val w * c2| ≤ 1 / 510 := by
    rw [abs_mul]; have := mul_le_mul hw b2' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fq, eq⟩ := mul_add_two fw f2 f1 (B := 1) (by rw [v2]; linarith only [hw2])
    (by rw [v2, v1]; linarith only [hB]) (by norm_num)
  rw [v1, v2] at eq
  simp only [List.map_cons, List.map_nil, hornR, mul_zero, add_zero]
  have e : (c1 : ℝ) + val w * c2 = val w * c2 + c1 := by ring
  rw [e]
  refine ⟨fq, ?_, by linarith only [hB]⟩
  unfold q2nf
  linarith only [eq, hB, hw2]

/-- The `LRQ` of the coefficient words `w1`, `w2`, without FMA. -/
def lrq2n (w1 w2 : Nat) (c1 c2 : ℚ) (h : q2OK w1 w2 c1 c2 = true) : LRQ where
  qf := q2nf w1 w2
  qIR := q2nIR w1 w2
  eval := fun pool _ ρ a b => q2nIR_eval w1 w2 pool ρ a b
  Qc := [c1, c2]
  spec := q2n_spec h

end Mathri.Log2
