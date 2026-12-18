/-
The polynomial of `mathri_asinf_cr` and `mathri_acosf_cr` on the square-root reduction
(`Mathri.Atan.asqPolyM`, Estrin's scheme in the mode `m`): on an exact `0 ≤ w ≤ 1/4` it is within
`72854·2^-70 ≈ 0.56·2^-53` of `P(w)` in every mode (`asqPolyM_err`), as `Mathri.Atan.sqPoly_err`
is in round-to-nearest. Each step (`asq_mulB`, `asq_fmaB`) carries an exact value `X`, a bound
`|X| ≤ M` and an error bound `|x - X| ≤ E`; one rounding in the mode `m` errs by at most
`2^-52·|z| + 2^-1074` (`Mathri.F64.roundAtM_err`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.SqFn
public import Mathri.Atan.F64.P0.SqPoly
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats Mathri.Atan.F64.P0.SqData Mathri.Sinh
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

section
variable (m : Mode)

/-- One multiplication in the mode `m` on inexact operands. -/
theorem asq_mulB {a b : Binary64} {A B EA EB MA MB M E : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB) (hA : |A| ≤ MA) (hB : |B| ≤ MB)
    (hM : MA * MB ≤ M)
    (hE : (MA + EA) * EB + MB * EA + ((MA + EA) * (MB + EB)) / 2 ^ 52 + 1 / 2 ^ 200 ≤ E)
    (hbig : (MA + EA) * (MB + EB) ≤ 2 ^ 60) :
    Fin64 (mul64M m a b) ∧ |val (mul64M m a b) - A * B| ≤ E ∧ |A * B| ≤ M := by
  have hEA : 0 ≤ EA := (abs_nonneg _).trans ea
  have hEB : 0 ≤ EB := (abs_nonneg _).trans eb
  have ha : |val a| ≤ MA + EA := by have := abs_le_of_sub ea; linarith only [this, hA]
  have hb : |val b| ≤ MB + EB := by have := abs_le_of_sub eb; linarith only [this, hB]
  obtain ⟨f, e, -⟩ := rm_mul m fa fb ha hb (hbig.trans (by norm_num))
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  have hm : |val a * val b - A * B| ≤ (MA + EA) * EB + MB * EA := by
    have := err_mul (x := val b) (x' := B) (y := val a) (y' := A) eb ea hB ha
    rw [mul_comm (val a), mul_comm A]; linarith only [this]
  have hp : |val a * val b| ≤ (MA + EA) * (MB + EB) := pm ha hb
  refine ⟨f, ?_, (pm hA hB).trans hM⟩
  have := abs_sub_le (val (mul64M m a b)) (val a * val b) (A * B)
  rw [hu] at e
  have h1 : 1 / 2 ^ 52 * |val a * val b| ≤ (MA + EA) * (MB + EB) / 2 ^ 52 := by
    linarith only [hp]
  linarith only [this, e, hm, h1, hη, hE]

/-- One FMA in the mode `m` on inexact operands. -/
theorem asq_fmaB {a b c : Binary64} {A B C EA EB EC MA MB MC M E : ℝ} (fa : Fin64 a)
    (fb : Fin64 b) (fc : Fin64 c) (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB)
    (ec : |val c - C| ≤ EC) (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC)
    (hM : MA * MB + MC ≤ M)
    (hE : (MA + EA) * EB + MB * EA + EC + ((MA + EA) * (MB + EB) + (MC + EC)) / 2 ^ 52 +
      1 / 2 ^ 200 ≤ E)
    (hbig : (MA + EA) * (MB + EB) + (MC + EC) ≤ 2 ^ 60) :
    Fin64 (fma64M m a b c) ∧ |val (fma64M m a b c) - (A * B + C)| ≤ E ∧ |A * B + C| ≤ M := by
  have hEA : 0 ≤ EA := (abs_nonneg _).trans ea
  have hEB : 0 ≤ EB := (abs_nonneg _).trans eb
  have ha : |val a| ≤ MA + EA := by have := abs_le_of_sub ea; linarith only [this, hA]
  have hb : |val b| ≤ MB + EB := by have := abs_le_of_sub eb; linarith only [this, hB]
  have hc : |val c| ≤ MC + EC := by have := abs_le_of_sub ec; linarith only [this, hC]
  obtain ⟨f, e, -⟩ := rm_fma m fa fb fc ha hb hc (hbig.trans (by norm_num))
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  have hm : |val a * val b - A * B| ≤ (MA + EA) * EB + MB * EA := by
    have := err_mul (x := val b) (x' := B) (y := val a) (y' := A) eb ea hB ha
    rw [mul_comm (val a), mul_comm A]; linarith only [this]
  have hp : |val a * val b + val c| ≤ (MA + EA) * (MB + EB) + (MC + EC) :=
    (abs_add_le _ _).trans (add_le_add (pm ha hb) hc)
  refine ⟨f, ?_, ((abs_add_le _ _).trans (add_le_add (pm hA hB) hC)).trans hM⟩
  have h1 := abs_sub_le (val (fma64M m a b c)) (val a * val b + val c) (A * B + C)
  have h2 : |val a * val b + val c - (A * B + C)| ≤ (MA + EA) * EB + MB * EA + EC := by
    rw [show val a * val b + val c - (A * B + C) = (val a * val b - A * B) + (val c - C) by ring]
    exact (abs_add_le _ _).trans (add_le_add hm ec)
  rw [hu] at e
  have h3 : 1 / 2 ^ 52 * |val a * val b + val c| ≤
      ((MA + EA) * (MB + EB) + (MC + EC)) / 2 ^ 52 := by
    linarith only [hp]
  linarith only [h1, h2, e, h3, hη, hE]

/-- **The polynomial's evaluation in the mode `m`**: within `0.56·2^-53` of `P(w)` on an exact
`w` of `[0, 1/4]`. -/
theorem asqPolyM_err {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    Fin64 (asqPolyM m w) ∧ |val (asqPolyM m w) - hb sqP (val w)| ≤ 72854 / 2 ^ 70 := by
  have ew := sq_self (val w)
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  have bc0 : |val (d64 wC0)| ≤ 699051 / 2 ^ 22 := by rw [c0_spec.2]; norm_num
  have bc1 : |val (d64 wC1)| ≤ 314573 / 2 ^ 22 := by rw [c1_spec.2]; norm_num
  have bc2 : |val (d64 wC2)| ≤ 748983 / 2 ^ 24 := by rw [c2_spec.2]; norm_num
  have bc3 : |val (d64 wC3)| ≤ 1019449 / 2 ^ 25 := by rw [c3_spec.2]; norm_num
  have bc4 : |val (d64 wC4)| ≤ 750685 / 2 ^ 25 := by rw [c4_spec.2]; norm_num
  have bc5 : |val (d64 wC5)| ≤ 582275 / 2 ^ 25 := by rw [c5_spec.2]; norm_num
  have bc6 : |val (d64 wC6)| ≤ 936789 / 2 ^ 26 := by rw [c6_spec.2]; norm_num
  have bc7 : |val (d64 wC7)| ≤ 1558437 / 2 ^ 27 := by rw [c7_spec.2]; norm_num
  have bc8 : |val (d64 wC8)| ≤ 1249761 / 2 ^ 27 := by rw [c8_spec.2]; norm_num
  have bc9 : |val (d64 wC9)| ≤ 1453133 / 2 ^ 27 := by rw [c9_spec.2]; norm_num
  have bc10 : |val (d64 wC10)| ≤ 530499 / 2 ^ 28 := by rw [c10_spec.2]; norm_num
  have bc11 : |val (d64 wC11)| ≤ 1023041 / 2 ^ 25 := by rw [c11_spec.2]; norm_num
  have bc12 : |val (d64 wC12)| ≤ 279001 / 2 ^ 23 := by rw [c12_spec.2]; norm_num
  have bc13 : |val (d64 wC13)| ≤ 631391 / 2 ^ 24 := by rw [c13_spec.2]; norm_num
  obtain ⟨f_w2, e_w2, b_w2⟩ := asq_mulB m fw fw ew ew bw bw
    (M := 1 / 2 ^ 4) (E := 65537 / 2 ^ 72) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f_w4, e_w4, b_w4⟩ := asq_mulB m f_w2 f_w2 e_w2 e_w2 b_w2 b_w2
    (M := 1 / 2 ^ 8) (E := 98306 / 2 ^ 75) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f_w8, e_w8, b_w8⟩ := asq_mulB m f_w4 f_w4 e_w4 e_w4 b_w4 b_w4
    (M := 1 / 2 ^ 16) (E := 114691 / 2 ^ 82) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f_p1, e_p1, b_p1⟩ := asq_fmaB m fw c2_spec.1 c1_spec.1 ew (sq_self _) (sq_self _)
    bw bc2 bc1 (M := 722769 / 2 ^ 23) (E := 90347 / 2 ^ 72) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_p3, e_p3, b_p3⟩ := asq_fmaB m fw c4_spec.1 c3_spec.1 ew (sq_self _) (sq_self _)
    bw bc4 bc3 (M := 1207121 / 2 ^ 25) (E := 75446 / 2 ^ 73) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_p5, e_p5, b_p5⟩ := asq_fmaB m fw c6_spec.1 c5_spec.1 ew (sq_self _) (sq_self _)
    bw bc6 bc5 (M := 349687 / 2 ^ 24) (E := 87422 / 2 ^ 74) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_p7, e_p7, b_p7⟩ := asq_fmaB m fw c8_spec.1 c7_spec.1 ew (sq_self _) (sq_self _)
    bw bc8 bc7 (M := 935439 / 2 ^ 26) (E := 116930 / 2 ^ 75) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_p9, e_p9, b_p9⟩ := asq_fmaB m fw c10_spec.1 c9_spec.1 ew (sq_self _) (sq_self _)
    bw bc10 bc9 (M := 759723 / 2 ^ 26) (E := 94966 / 2 ^ 75) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_p11, e_p11, b_p11⟩ := asq_fmaB m fw c12_spec.1 c11_spec.1 ew (sq_self _) (sq_self _)
    bw bc12 bc11 (M := 651021 / 2 ^ 24) (E := 81378 / 2 ^ 73) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_q0, e_q0, b_q0⟩ := asq_fmaB m f_w2 f_p3 f_p1 e_w2 e_p3 e_p1
    b_w2 b_p3 b_p1 (M := 1483261 / 2 ^ 24) (E := 93884 / 2 ^ 71) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_q1, e_q1, b_q1⟩ := asq_fmaB m f_w2 f_p7 f_p5 e_w2 e_p7 e_p5
    b_w2 b_p7 b_p5 (M := 1457213 / 2 ^ 26) (E := 92903 / 2 ^ 73) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_q2, e_q2, b_q2⟩ := asq_fmaB m f_w2 f_p11 f_p9 e_w2 e_p11 e_p9
    b_w2 b_p11 b_p9 (M := 1844957 / 2 ^ 27) (E := 125483 / 2 ^ 74) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_r0, e_r0, b_r0⟩ := asq_fmaB m f_w4 f_q1 f_q0 e_w4 e_q1 e_q0
    b_w4 b_q1 b_q0 (M := 1484685 / 2 ^ 24) (E := 70253 / 2 ^ 70) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_r1, e_r1, b_r1⟩ := asq_fmaB m f_w4 c13_spec.1 f_q2 e_w4 (sq_self _) e_q2
    b_w4 bc13 b_q2 (M := 116543 / 2 ^ 23) (E := 92803 / 2 ^ 73) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_pp, e_pp, b_pp⟩ := asq_fmaB m f_w8 f_r1 f_r0 e_w8 e_r1 e_r0
    b_w8 b_r1 b_r0 (M := 1484689 / 2 ^ 24) (E := 93452 / 2 ^ 70) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f_P, e_P, -⟩ := asq_fmaB m fw f_pp c0_spec.1 ew e_pp (sq_self _)
    bw b_pp bc0 (M := 1583689 / 2 ^ 23) (E := 72854 / 2 ^ 70) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨f_P, ?_⟩
  convert e_P using 3
  · rfl
  simp only [hb, sqP, sqT, c0_spec.2, c1_spec.2, c2_spec.2, c3_spec.2, c4_spec.2, c5_spec.2,
    c6_spec.2, c7_spec.2, c8_spec.2, c9_spec.2, c10_spec.2, c11_spec.2, c12_spec.2, c13_spec.2]
  push_cast
  ring

end

end Mathri.Atan
