/-
The FMA-free quotient on [0, 1/4] in the caller's rounding mode.
All bounds on the evaluation error below use the unit 2^-52.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.SqRatCert
public import Mathri.Atan.F32.CR.CellPoly.SqPoly
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan.SqRat

open Mathri.F64 FloatLib.Floats Mathri.Atan.F64.P0.SqData Mathri.Sinh
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxHeartbeats 800000

variable (m : Mode)

/-- One Horner step with an exact coefficient and two roundings. -/
private theorem step {a w b : Binary64} {B A M E M' E' : ℝ}
    (fw : Fin64 w) (hw : |val w| ≤ 1 / 4)
    (fa : Fin64 a) (ha : |val a| ≤ A) (fb : Fin64 b)
    (eb : |val b - B| ≤ E / 2 ^ 52) (bb : |B| ≤ M)
    (hM : A + M / 4 ≤ M') (hE : E / 4 + M / 2 + A + 1 / 1000000 ≤ E')
    (h : A + M + E ≤ 12) :
    Fin64 (add64M m a (mul64M m w b)) ∧
      |val (add64M m a (mul64M m w b)) - (val a + val w * B)| ≤ E' / 2 ^ 52 ∧
      |val a + val w * B| ≤ M' := by
  have a0 := (abs_nonneg _).trans ha
  have m0 := (abs_nonneg _).trans bb
  have e0 : 0 ≤ E := by linarith only [eb, abs_nonneg (val b - B)]
  obtain ⟨fp, ep, bp⟩ := asq_mulB m fw fb (sq_self _) eb hw bb
    (M := M / 4) (E := (E / 4 + M / 4 + 1 / 4000000) / 2 ^ 52)
    (by linarith) (by linarith only [a0, m0, h]) (by linarith only [h, a0, e0])
  have hp := (abs_le_of_sub ep).trans (add_le_add bp le_rfl)
  obtain ⟨f, e, -⟩ := rm_add m fa fp ha hp (by linarith only [h, a0, e0, m0])
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have ht : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  rw [hu] at e
  refine ⟨f, ?_, ((abs_add_le _ _).trans (add_le_add ha bp)).trans hM⟩
  have hz := (abs_add_le _ _).trans (add_le_add ha hp)
  have q := abs_sub_le (val (add64M m a (mul64M m w b)))
    (val a + val (mul64M m w b)) (val a + val w * B)
  rw [add_sub_add_left_eq_sub] at q
  linarith only [q, e, ep, ht, hz, hE, h, a0, e0, m0]

private theorem nEval_err {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 4) :
    Fin64 (nEval m w) ∧ |val (nEval m w) - nVal (val w)| ≤ 45 / 100 / 2 ^ 52 := by
  have a0 : |val (d64 n0)| ≤ 166667 / 1000000 := by rw [n0_spec.2]; norm_num
  have a1 : |val (d64 n1)| ≤ 295978 / 1000000 := by rw [n1_spec.2]; norm_num
  have a2 : |val (d64 n2)| ≤ 159395 / 1000000 := by rw [n2_spec.2]; norm_num
  have a3 : |val (d64 n3)| ≤ 25330 / 1000000 := by rw [n3_spec.2]; norm_num
  have a4 : |val (d64 n4)| ≤ 258 / 1000000 := by rw [n4_spec.2]; norm_num
  have e4 : |val (d64 n4) - val (d64 n4)| ≤ 0 / 2 ^ 52 := by simp
  obtain ⟨f3, e3, b3⟩ := step m fw hw n3_spec.1 a3 n4_spec.1 e4 a4
    (M' := 25395 / 1000000) (E' := 25460 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f2, e2, b2⟩ := step m fw hw n2_spec.1 a2 f3 e3 b3
    (M' := 165744 / 1000000) (E' := 178459 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f1, e1, b1⟩ := step m fw hw n1_spec.1 a1 f2 e2 b2
    (M' := 337414 / 1000000) (E' := 423466 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f0, e0, -⟩ := step m fw hw n0_spec.1 a0 f1 e1 b1
    (M' := 251021 / 1000000) (E' := 441242 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f0, e0.trans (by norm_num)⟩

private theorem dEval_err {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 4) :
    Fin64 (dEval m w) ∧ |val (dEval m w) - dVal (val w)| ≤ 33 / 10 / 2 ^ 52 := by
  have a0 : |val (d64 d0)| ≤ 1000000 / 1000000 := by rw [d0_spec.2]; norm_num
  have a1 : |val (d64 d1)| ≤ 2225864 / 1000000 := by rw [d1_spec.2]; norm_num
  have a2 : |val (d64 d2)| ≤ 1690146 / 1000000 := by rw [d2_spec.2]; norm_num
  have a3 : |val (d64 d3)| ≤ 498621 / 1000000 := by rw [d3_spec.2]; norm_num
  have a4 : |val (d64 d4)| ≤ 44728 / 1000000 := by rw [d4_spec.2]; norm_num
  have e4 : |val (d64 d4) - val (d64 d4)| ≤ 0 / 2 ^ 52 := by simp
  obtain ⟨f3, e3, b3⟩ := step m fw hw d3_spec.1 a3 d4_spec.1 e4 a4
    (M' := 509803 / 1000000) (E' := 520986 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f2, e2, b2⟩ := step m fw hw d2_spec.1 a2 f3 e3 b3
    (M' := 1817597 / 1000000) (E' := 2075295 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f1, e1, b1⟩ := step m fw hw d1_spec.1 a1 f2 e2 b2
    (M' := 2680264 / 1000000) (E' := 3653488 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f0, e0, -⟩ := step m fw hw d0_spec.1 a0 f1 e1 b1
    (M' := 1670066 / 1000000) (E' := 3253505 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f0, e0.trans (by norm_num)⟩


/-- The difference from the degree-13 polynomial includes the error of
approximating it, both Horner evaluations and the final division. -/
theorem eval_err {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    Fin64 (eval m w) ∧ |val (eval m w) - hb sqP (val w)| ≤ 37 / 10 / 2 ^ 52 := by
  have hw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  obtain ⟨fn, en⟩ := nEval_err m fw hw
  obtain ⟨fd, ed⟩ := dEval_err m fw hw
  obtain ⟨ea, hd⟩ := approx h0 h1
  have hP := sqP_le h0 h1
  set P := hb sqP (val w)
  set a := val (nEval m w)
  set b := val (dEval m w)
  have hb0 : 538 / 1000 ≤ b := by linarith only [hd, (abs_le.mp ed).1]
  have hb1 : 0 < b := lt_of_lt_of_le (by norm_num) hb0
  have ez : |P * (b - dVal (val w))| ≤ 19 / 100 * (33 / 10 / 2 ^ 52) := by
    rw [abs_mul]
    exact mul_le_mul hP ed (abs_nonneg _) (by norm_num)
  have e : |a / b - P| ≤ 35 / 10 / 2 ^ 52 := by
    rw [div_sub' hb1.ne', abs_div, abs_of_pos hb1, div_le_iff₀ hb1]
    apply abs_le.mpr
    rw [abs_le] at ez en ea
    constructor <;> linarith only [hb0, ez, en, ea]
  have q : |a / b| ≤ 191 / 1000 := by
    have := abs_le_of_sub e
    linarith only [this, hP]
  obtain ⟨f, eq⟩ := divM_err m fn fd hb1.ne' (q.trans (by norm_num))
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have ht : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  change |val (eval m w) - a / b| ≤ 2 * u * |a / b| + 2 * η at eq
  rw [hu] at eq
  refine ⟨f, ?_⟩
  have h := abs_sub_le (val (eval m w)) (a / b) P
  linarith only [eq, q, e, ht, h]

end Mathri.Atan.SqRat
