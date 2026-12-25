/-
The polynomials of the lower tiers of the binary64 logarithms (`Mathri.Log.F64.PnKer`): the cubic
`Q(w) = C1 + C2·w + C3·w² + C4·w³` by Estrin's scheme,

    q = fma(w2, fma(w, C4, C3), fma(w, C2, C1)),

within `2u` of `Q(w)` for `|w| ≤ 1/255`, as an `LRQ` (`lrq4`), and what `LNInst` asks of the
coefficients from a check against the series (`lnPoly`). `p20` takes `C1 + C2·w`, `Mathri.Log2.lrq2`.
-/
module

public import Mathri.Log.F64.PnKer
public import Mathri.Log2.F64.P26.Kernel
public import Mathri.Log2.P1.Poly
import Mathri.Log2.F64.P1.Kernel

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `q` on `w` and `w2`. -/
def q4f (c1 c2 c3 c4 : Nat) (w w2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w (d64 c4) (d64 c3))
    (ExecFloat.Binary.fma w (d64 c2) (d64 c1))

/-- `q`, on `[w2, w, …]`. -/
def q4IR (c1 c2 c3 c4 : Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .fma64 (v# 0) (.fma64 (v# 1) (.f64 c4) (.f64 c3)) (.fma64 (v# 1) (.f64 c2) (.f64 c1))

theorem q4IR_eval (c1 c2 c3 c4 : Nat) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ)
    (w2 w : Binary64) :
    (q4IR c1 c2 c3 c4 (Γ := Γ)).evalP pool (.cons w2 (.cons w ρ)) = q4f c1 c2 c3 c4 w w2 := by
  simp only [q4IR, Exp.evalP, Env.get]
  rfl

/-- The coefficients' obligations: the words decode, and the bounds. -/
def q4OK (w1 w2 w3 w4 : Nat) (c1 c2 c3 c4 : ℚ) : Bool :=
  decodes w1 c1 && decodes w2 c2 && decodes w3 c3 && decodes w4 c4 && decide (|c1| ≤ 3 / 4) &&
    decide (|c2| ≤ 1 / 2) && decide (|c3| ≤ 1 / 2) && decide (|c4| ≤ 1 / 2)

theorem q4_spec {w1 w2 w3 w4 : Nat} {c1 c2 c3 c4 : ℚ} (h : q4OK w1 w2 w3 w4 c1 c2 c3 c4 = true)
    (w ww : Binary64) (fw : Fin64 w) (fww : Fin64 ww) (hw : |val w| ≤ 1 / 255)
    (hww : |val ww - val w * val w| ≤ 1 / 2 ^ 53 * |val w * val w| + 1 / 2 ^ 1075) :
    Fin64 (q4f w1 w2 w3 w4 w ww) ∧
      |val (q4f w1 w2 w3 w4 w ww) - hornR ([c1, c2, c3, c4].map (fun q : ℚ => (q : ℝ))) (val w)| ≤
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
  obtain ⟨fa1, ea1, -⟩ := fma_step fw f2 f1 (B := 1) (by rw [v2, v1]; linarith only [hB1]) (by norm_num)
  obtain ⟨fa2, ea2, -⟩ := fma_step fw f4 f3 (B := 1) (by rw [v4, v3]; linarith only [hB2]) (by norm_num)
  rw [v2, v1] at ea1
  rw [v4, v3] at ea2
  have e1 := rnd_abs (by norm_num) ea1 hB1
  have e2 := rnd_abs (by norm_num) ea2 hB2
  unfold q4f
  set a1 := ExecFloat.Binary.fma w (d64 w2) (d64 w1)
  set a2 := ExecFloat.Binary.fma w (d64 w4) (d64 w3)
  have ba1 : |val a1| ≤ 77 / 100 := by
    have := abs_sub_abs_le_abs_sub (val a1) (val w * c2 + c1); linarith only [this, e1, hB1, hη]
  have ba2 : |val a2| ≤ 52 / 100 := by
    have := abs_sub_abs_le_abs_sub (val a2) (val w * c4 + c3); linarith only [this, e2, hB2, hη]
  have hbq := fma_bound hWW ba2 ba1
  obtain ⟨fq, eq, -⟩ := fma_step fww fa2 fa1 (B := 1) (by linarith only [hbq]) (by norm_num)
  have e3 := rnd_abs (by norm_num) eq hbq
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
  have t1 := abs_add_le (val (ExecFloat.Binary.fma ww a2 a1) - (val ww * val a2 + val a1))
    ((val ww * val a2 - val w * val w * (val w * c4 + c3)) + (val a1 - (val w * c2 + c1)))
  have t2 := abs_add_le (val ww * val a2 - val w * val w * (val w * c4 + c3))
    (val a1 - (val w * c2 + c1))
  rw [show val (ExecFloat.Binary.fma ww a2 a1) - (val ww * val a2 + val a1) +
      ((val ww * val a2 - val w * val w * (val w * c4 + c3)) + (val a1 - (val w * c2 + c1))) =
      val (ExecFloat.Binary.fma ww a2 a1) -
        (val w * val w * (val w * c4 + c3) + (val w * c2 + c1)) by ring] at t1
  linarith only [t1, t2, e1, e3, e4, hη]

/-- The `LRQ` of the coefficient words `w1 … w4`. -/
def lrq4 (w1 w2 w3 w4 : Nat) (c1 c2 c3 c4 : ℚ) (h : q4OK w1 w2 w3 w4 c1 c2 c3 c4 = true) : LRQ where
  qf := q4f w1 w2 w3 w4
  qIR := q4IR w1 w2 w3 w4
  eval := fun pool _ ρ a b => q4IR_eval w1 w2 w3 w4 pool ρ a b
  Qc := [c1, c2, c3, c4]
  spec := q4_spec h

/-- The polynomial obligation of `LNInst` from one on `[-1/1000, 1/1000]` against the series to
degree `N`, within `ε`: `φ ≥ ε + 1000^-N/((999/1000)·0.69)` covers the series' tail. -/
theorem lnPoly {L : ℝ} (hL : 69 / 100 ≤ L) {cs : List ℚ} {N : ℕ} {ε φ : ℝ}
    (hob : ∀ w ∈ Set.Icc (-(1 / 1000) : ℝ) (1 / 1000),
      |hornR (subCoefs (cs.map (fun q : ℚ => (q : ℝ))) (logCoefs L 0 N)) w| ≤ ε)
    (hφ : ε + (1 / 1000) ^ N / (999 / 1000 * (69 / 100)) ≤ φ) :
    ∀ w : ℝ, |w| ≤ 1 / 1000 →
      |w * hornR (cs.map (fun q : ℚ => (q : ℝ))) w - Real.log (1 + w) / L| ≤ φ * |w| := by
  intro w hw
  have hL0 : 0 < L := by linarith only [hL]
  have h := p1Approx hL0 hob (abs_le.1 hw) hw (by norm_num)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg w))
  have : (1 / 1000 : ℝ) ^ N / ((1 - 1 / 1000) * L) ≤ (1 / 1000) ^ N / (999 / 1000 * (69 / 100)) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num; linarith only [hL])
  linarith only [this, hφ]

end Mathri.Log
