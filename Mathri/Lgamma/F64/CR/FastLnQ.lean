/-
The series factor `Q(w) = 1/3 - w/4 + … + w^8/11` of `Mathri.Lgamma.lnDD`: `1/3 + w·h`, `h` by
Estrin's scheme on the other coefficients, within `0.62·2^-53` for `|w| ≤ 2^-9 + 2^-45` (`ln_q`).
-/
module

public import Mathri.Lgamma.F64.CR.FastHorn
public import Mathri.Lgamma.F64.CR.FastLnTab

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-- `a·w + b` of small terms. -/
private theorem ln_node (nf : Bool) {a w b : Binary64} (fa : Fin64 a) (fw' : Fin64 w)
    (fb : Fin64 b) (ha : |val a| ≤ 34 / 100) (hw : |val w| ≤ 1 / 500)
    (hb : |val b| ≤ 336 / 1000) :
    Fin64 (pdMA nf a w b) ∧ |val (pdMA nf a w b) - (val a * val w + val b)| ≤ 11 / 10 / 2 ^ 53 ∧
      |val (pdMA nf a w b)| ≤ |val b| + 7 / 10000 := by
  have aw : |val a * val w| ≤ 34 / 100 * (1 / 500) := by
    rw [abs_mul]; exact mul_le_mul ha hw (abs_nonneg _) (by norm_num)
  have big : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 900 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  obtain ⟨f, e⟩ := op_ma nf fa fw' fb (big _ (aw.trans (by norm_num)))
    (big _ (hb.trans (by norm_num)))
  have e' : |val (pdMA nf a w b) - (val a * val w + val b)| ≤ 11 / 10 / 2 ^ 53 := by
    refine e.trans ?_
    have h := mul_le_mul_of_nonneg_left (add_le_add aw hb) (show (0 : ℝ) ≤ 3 / 2 ^ 53 by positivity)
    have n : (3 : ℝ) / 2 ^ 53 * (34 / 100 * (1 / 500) + 336 / 1000) + 1 / 2 ^ 998 ≤
        11 / 10 / 2 ^ 53 := by norm_num
    linarith only [h, n]
  refine ⟨f, e', ?_⟩
  have h1 := abs_le_of_sub e'
  have h2 := abs_add_le (val a * val w) (val b)
  have n : (11 : ℝ) / 10 / 2 ^ 53 + 34 / 100 * (1 / 500) ≤ 7 / 10000 := by norm_num
  linarith only [h1, h2, aw, n]

/-- Estrin's scheme on the coefficients `c₁ … c₈` of `Q`. -/
private theorem ln_estrin (nf : Bool) {W : Binary64} (fW : Fin64 W)
    (hW : |val W| ≤ 1 / 512 + 1 / 2 ^ 45) {c1 c2 c3 c4 c5 c6 c7 c8 : Binary64}
    (h1 : Fin64 c1 ∧ |val c1| ≤ 334 / 1000) (h2 : Fin64 c2 ∧ |val c2| ≤ 334 / 1000)
    (h3 : Fin64 c3 ∧ |val c3| ≤ 334 / 1000) (h4 : Fin64 c4 ∧ |val c4| ≤ 334 / 1000)
    (h5 : Fin64 c5 ∧ |val c5| ≤ 334 / 1000) (h6 : Fin64 c6 ∧ |val c6| ≤ 334 / 1000)
    (h7 : Fin64 c7 ∧ |val c7| ≤ 334 / 1000) (h8 : Fin64 c8 ∧ |val c8| ≤ 334 / 1000) :
    let r := pdMA nf (pdMA nf (pdMA nf c8 W c7) (W * W) (pdMA nf c6 W c5)) (W * W * (W * W))
      (pdMA nf (pdMA nf c4 W c3) (W * W) (pdMA nf c2 W c1))
    Fin64 r ∧ |val r - rv (val W) [val c1, val c2, val c3, val c4, val c5, val c6, val c7,
      val c8]| ≤ 1 / 2 ^ 50 := by
  intro r
  set x := val W with hx
  have hW' : |val W| ≤ 1 / 500 := hW.trans (by norm_num)
  have big : ∀ y : ℝ, y ≤ 1 → y ≤ 2 ^ 1000 := fun y h => h.trans (one_le_pow₀ (by norm_num))
  have XX : |x * x| ≤ (1 / 500) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hW' hW' (abs_nonneg _) (by norm_num)
  obtain ⟨f2, -, e2⟩ := op_mul fW fW (by
    rw [← hx]; exact big _ (XX.trans (by norm_num)))
  rw [← hx] at e2
  have e2' : |val (W * W) - x ^ 2| ≤ 1 / 2 ^ 70 := by
    rw [sq x]
    refine e2.trans ((add_le_add (mul_le_mul_of_nonneg_left XX (by norm_num)) le_rfl).trans ?_)
    norm_num
  have w2 : |val (W * W)| ≤ 1 / 500 := by
    have h := abs_le_of_sub e2'
    rw [sq x] at h
    have n : (1 : ℝ) / 2 ^ 70 + (1 / 500) ^ 2 ≤ 1 / 500 := by norm_num
    linarith only [h, XX, n]
  have w2' : |val (W * W)| ≤ 1 / 200000 := by
    have h := abs_le_of_sub e2'
    rw [sq x] at h
    have n : (1 : ℝ) / 2 ^ 70 + (1 / 500) ^ 2 ≤ 1 / 200000 := by norm_num
    linarith only [h, XX, n]
  have w44 : |val (W * W) * val (W * W)| ≤ 1 / 500 := by
    rw [abs_mul]
    exact (mul_le_mul w2 w2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f4, -, e4⟩ := op_mul f2 f2 (big _ (w44.trans (by norm_num)))
  have w4 : |val (W * W * (W * W))| ≤ 1 / 500 := by
    have h := abs_le_of_sub e4
    have h2 := mul_le_mul w2' w2' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 200000)
    rw [← abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 200000 * (1 / 200000)) + 1 / 2 ^ 1000 +
        1 / 200000 * (1 / 200000) ≤ 1 / 500 := by norm_num
    linarith only [h, h2, h3, n]
  have e4' : |val (W * W * (W * W)) - x ^ 4| ≤ 1 / 2 ^ 61 := by
    have h := abs_sub_le (val (W * W * (W * W))) (val (W * W) * val (W * W)) (x ^ 4)
    have h1' := e4.trans (add_le_add (mul_le_mul_of_nonneg_left w44 (by norm_num)) le_rfl)
    have d : |val (W * W) * val (W * W) - x ^ 4| ≤ 1 / 2 ^ 70 * (2 / 500) := by
      rw [show val (W * W) * val (W * W) - x ^ 4 =
        (val (W * W) - x ^ 2) * (val (W * W) + x ^ 2) by ring, abs_mul]
      refine mul_le_mul e2' ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      have : |x ^ 2| ≤ 1 / 500 := by
        rw [sq x]; exact XX.trans (by norm_num)
      linarith only [w2, this]
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 500) + 1 / 2 ^ 1000 + 1 / 2 ^ 70 * (2 / 500) ≤
        1 / 2 ^ 61 := by norm_num
    exact h.trans ((add_le_add h1' d).trans n)
  have c : ∀ y : ℝ, y ≤ 334 / 1000 → y ≤ 34 / 100 := fun y h => h.trans (by norm_num)
  have c' : ∀ y : ℝ, y ≤ 334 / 1000 → y ≤ 336 / 1000 := fun y h => h.trans (by norm_num)
  obtain ⟨g1, a1, m1⟩ := ln_node nf h2.1 fW h1.1 (c _ h2.2) hW' (c' _ h1.2)
  obtain ⟨g3, a3, m3⟩ := ln_node nf h4.1 fW h3.1 (c _ h4.2) hW' (c' _ h3.2)
  obtain ⟨g5, a5, m5⟩ := ln_node nf h6.1 fW h5.1 (c _ h6.2) hW' (c' _ h5.2)
  obtain ⟨g7, a7, m7⟩ := ln_node nf h8.1 fW h7.1 (c _ h8.2) hW' (c' _ h7.2)
  have s : ∀ y z : ℝ, y ≤ z + 7 / 10000 → z ≤ 334 / 1000 → y ≤ 335 / 1000 := fun y z h h' => by
    linarith only [h, h']
  have p1 := s _ _ m1 h1.2
  have p3 := s _ _ m3 h3.2
  have p5 := s _ _ m5 h5.2
  have p7 := s _ _ m7 h7.2
  have d : ∀ y : ℝ, y ≤ 335 / 1000 → y ≤ 34 / 100 := fun y h => h.trans (by norm_num)
  have d' : ∀ y : ℝ, y ≤ 335 / 1000 → y ≤ 336 / 1000 := fun y h => h.trans (by norm_num)
  obtain ⟨g2, a2, m2⟩ := ln_node nf g3 f2 g1 (d _ p3) w2 (d' _ p1)
  obtain ⟨g6, a6, m6⟩ := ln_node nf g7 f2 g5 (d _ p7) w2 (d' _ p5)
  have q2 : |val (pdMA nf (pdMA nf c4 W c3) (W * W) (pdMA nf c2 W c1))| ≤ 336 / 1000 := by
    linarith only [m2, p1]
  have q6 : |val (pdMA nf (pdMA nf c8 W c7) (W * W) (pdMA nf c6 W c5))| ≤ 34 / 100 := by
    linarith only [m6, p5]
  obtain ⟨g4, a4, -⟩ := ln_node nf g6 f4 g2 q6 w4 q2
  refine ⟨g4, ?_⟩
  change |val (pdMA nf (pdMA nf (pdMA nf c8 W c7) (W * W) (pdMA nf c6 W c5)) (W * W * (W * W))
    (pdMA nf (pdMA nf c4 W c3) (W * W) (pdMA nf c2 W c1))) - _| ≤ _
  -- the exact polynomial
  have x0 : |x| ≤ 1 / 500 := hW'
  have x2 : |x ^ 2| ≤ 1 / 500 := by rw [sq x]; exact XX.trans (by norm_num)
  have x4 : |x ^ 4| ≤ 1 / 500 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) x0 4).trans (by norm_num)
  have prop : ∀ {a w b A W0 B ea ew eb : ℝ}, |a - A| ≤ ea → |w - W0| ≤ ew → |b - B| ≤ eb →
      |w| ≤ 1 / 500 → |A| ≤ 1 → |(a * w + b) - (A * W0 + B)| ≤ ea / 500 + ew + eb := by
    intro a w b A W0 B ea ew eb ha hw hb hw1 hA
    have e : (a * w + b) - (A * W0 + B) = (a - A) * w + A * (w - W0) + (b - B) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hb)
    · rw [abs_mul, div_eq_mul_one_div]
      exact mul_le_mul ha hw1 (abs_nonneg _) ((abs_nonneg _).trans ha)
    · rw [abs_mul]
      exact (mul_le_mul hA hw (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have step : ∀ {r v T : ℝ} {e : ℝ}, |r - v| ≤ 11 / 10 / 2 ^ 53 → |v - T| ≤ e →
      |r - T| ≤ 11 / 10 / 2 ^ 53 + e := fun {r v T e} h h' =>
    (abs_sub_le r v T).trans (add_le_add h h')
  have le1 : ∀ {p q : ℝ}, |p| ≤ 334 / 1000 → |q| ≤ 334 / 1000 → |p * x + q| ≤ 1 := by
    intro p q hp hq
    have h := abs_add_le (p * x) q
    have h' : |p * x| ≤ 334 / 1000 * (1 / 500) := by
      rw [abs_mul]; exact mul_le_mul hp x0 (abs_nonneg _) (by norm_num)
    have n : (334 : ℝ) / 1000 * (1 / 500) + 334 / 1000 ≤ 1 := by norm_num
    linarith only [h, h', hq, n]
  have w0 : |val W - x| ≤ 0 := by rw [← hx, sub_self, abs_zero]
  have A2 := step a2 (prop a3 e2' a1 w2 (le1 h4.2 h3.2))
  have A6 := step a6 (prop a7 e2' a5 w2 (le1 h8.2 h7.2))
  have T6 : |(val c8 * x + val c7) * x ^ 2 + (val c6 * x + val c5)| ≤ 1 := by
    have h := abs_add_le ((val c8 * x + val c7) * x ^ 2) (val c6 * x + val c5)
    have k : ∀ {p q : ℝ}, |p| ≤ 334 / 1000 → |q| ≤ 334 / 1000 → |p * x + q| ≤ 335 / 1000 := by
      intro p q hp hq
      have h := abs_add_le (p * x) q
      have h' : |p * x| ≤ 334 / 1000 * (1 / 500) := by
        rw [abs_mul]; exact mul_le_mul hp x0 (abs_nonneg _) (by norm_num)
      have n : (334 : ℝ) / 1000 * (1 / 500) + 334 / 1000 ≤ 335 / 1000 := by norm_num
      linarith only [h, h', hq, n]
    have h' : |(val c8 * x + val c7) * x ^ 2| ≤ 335 / 1000 * (1 / 500) := by
      rw [abs_mul]; exact mul_le_mul (k h8.2 h7.2) x2 (abs_nonneg _) (by norm_num)
    have n : (335 : ℝ) / 1000 * (1 / 500) + 335 / 1000 ≤ 1 := by norm_num
    linarith only [h, h', k h6.2 h5.2, n]
  have A4 := step a4 (prop A6 e4' A2 w4 T6)
  have ev : ((val c8 * x + val c7) * x ^ 2 + (val c6 * x + val c5)) * x ^ 4 +
      ((val c4 * x + val c3) * x ^ 2 + (val c2 * x + val c1)) =
      rv x [val c1, val c2, val c3, val c4, val c5, val c6, val c7, val c8] := by
    simp only [rv]; ring
  rw [ev] at A4
  refine A4.trans ?_
  norm_num

/-- `Q(W)` as the program computes it. -/
theorem ln_q (nf : Bool) {W : Binary64} (fW : Fin64 W)
    (hW : |val W| ≤ 1 / 512 + 1 / 2 ^ 45) :
    let c : ℕ → Binary64 := fun k => fw (fc.getD (26 + k) 0)
    let q := pdMA nf (pdMA nf (pdMA nf (pdMA nf (c 8) W (c 7)) (W * W) (pdMA nf (c 6) W (c 5)))
      (W * W * (W * W))
      (pdMA nf (pdMA nf (c 4) W (c 3)) (W * W) (pdMA nf (c 2) W (c 1)))) W (c 0)
    Fin64 q ∧ |val q| ≤ 336 / 1000 ∧ |val q - (1 / 3 - val W / 4 + val W ^ 2 / 5 -
      val W ^ 3 / 6 + val W ^ 4 / 7 - val W ^ 5 / 8 + val W ^ 6 / 9 - val W ^ 7 / 10 +
      val W ^ 8 / 11)| ≤ 62 / 100 / 2 ^ 53 := by
  intro cw q
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := lnConsts_spec
  set c : ℕ → ℝ := fun k => val (fw (fc.getD (26 + k) 0)) with hcd
  have h0 := hc 0 (by norm_num)
  set rest := (List.range 8).map fun k => fc.getD (27 + k) 0 with hrest
  set Z : ℝ := 1 / 512 + 1 / 2 ^ 45 with hZ
  have hB : WordsLe rest (List.replicate 8 (334 / 1000)) := by
    have k : ∀ k < 8, Fin64 (fw (fc.getD (27 + k) 0)) ∧
        |val (fw (fc.getD (27 + k) 0))| ≤ 334 / 1000 := by
      intro k hk
      have := hc (k + 1) (by omega)
      rw [show 26 + (k + 1) = 27 + k by omega] at this
      exact ⟨this.1, this.2.2⟩
    unfold WordsLe
    rw [hrest]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.replicate]
    exact .cons (k 0 (by norm_num)) (.cons (k 1 (by norm_num)) (.cons (k 2 (by norm_num))
      (.cons (k 3 (by norm_num)) (.cons (k 4 (by norm_num)) (.cons (k 5 (by norm_num))
      (.cons (k 6 (by norm_num)) (.cons (k 7 (by norm_num)) .nil)))))))
  have hcw : ∀ k < 9, Fin64 (cw k) ∧ |val (cw k)| ≤ 334 / 1000 := fun k hk =>
    ⟨(hc k hk).1, (hc k hk).2.2⟩
  set h := pdMA nf (pdMA nf (pdMA nf (cw 8) W (cw 7)) (W * W) (pdMA nf (cw 6) W (cw 5)))
    (W * W * (W * W))
    (pdMA nf (pdMA nf (cw 4) W (cw 3)) (W * W) (pdMA nf (cw 2) W (cw 1))) with hh
  have eq : q = pdMA nf h W (cw 0) := rfl
  have r1 : ∀ k < 9, Fin64 (cw k) ∧ |val (cw k)| ≤ 334 / 1000 := hcw
  obtain ⟨fh, eh'⟩ := ln_estrin nf fW hW (r1 1 (by norm_num)) (r1 2 (by norm_num))
    (r1 3 (by norm_num)) (r1 4 (by norm_num)) (r1 5 (by norm_num)) (r1 6 (by norm_num))
    (r1 7 (by norm_num)) (r1 8 (by norm_num))
  change Fin64 h at fh
  set P := rv (val W) (rest.map fun w => val (fw w)) with hPd
  have ePr : P = rv (val W) [c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8] := by
    simp only [hPd, hrest, hcd, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil]
  change |val h - rv (val W) [c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8]| ≤ _ at eh'
  rw [← ePr] at eh'
  have hsum : hornSum Z (List.replicate 8 (334 / 1000)) ≤ 3347 / 10000 := by
    rw [hZ]; norm_num [hornSum, List.replicate]
  have hP : |P| ≤ 3347 / 10000 := by
    refine le_trans ?_ hsum
    exact rv_le hW hB
  have hhb : |val h| ≤ 3348 / 10000 := by
    have h1 := abs_le_of_sub eh'
    have h2 : (1 : ℝ) / 2 ^ 50 + 3347 / 10000 ≤ 3348 / 10000 := by norm_num
    linarith only [h1, h2, hP]
  have hhW : |val h * val W| ≤ 3348 / 10000 * Z := by
    rw [abs_mul]; exact mul_le_mul hhb hW (abs_nonneg _) (by norm_num)
  have hc0 := h0.2.2
  have big : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 900 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  have hZ1 : (3348 : ℝ) / 10000 * Z ≤ 1 := by rw [hZ]; norm_num
  obtain ⟨fq, eq'⟩ := op_ma' nf fh fW h0.1 (big _ (hhW.trans hZ1))
    (big _ (hc0.trans (by norm_num)))
  change Fin64 (pdMA nf h W (fw (fc.getD 26 0))) at fq
  change |val (pdMA nf h W (fw (fc.getD 26 0))) - (val h * val W + c 0)| ≤
    1 / 2 ^ 53 * |val h * val W + c 0| + _ * |val h * val W| + _ at eq'
  change |c 0| ≤ _ at hc0
  rw [← eq] at fq eq'
  have hsumb : |val h * val W + c 0| ≤ 3347 / 10000 := by
    have h1 := abs_add_le (val h * val W) (c 0)
    have h2 : (3348 : ℝ) / 10000 * Z + 334 / 1000 ≤ 3347 / 10000 := by rw [hZ]; norm_num
    linarith only [h1, h2, hhW, hc0]
  have eq'' : |val q - (val h * val W + c 0)| ≤ 34 / 100 / 2 ^ 53 := by
    refine eq'.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hsumb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hhW
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) by positivity)
    have h3 : (1 : ℝ) / 2 ^ 53 * (3347 / 10000) +
        1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * (3348 / 10000 * Z) + 1 / 2 ^ 998 ≤ 34 / 100 / 2 ^ 53 := by
      rw [hZ]; norm_num
    linarith only [h1, h2, h3]
  refine ⟨fq, ?_, ?_⟩
  · have h1 := abs_le_of_sub eq''
    have h2 : (34 : ℝ) / 100 / 2 ^ 53 + 3347 / 10000 ≤ 336 / 1000 := by norm_num
    linarith only [h1, h2, hsumb]
  have hd : ∀ k < 9, |c k - (-1) ^ k / (k + 3)| ≤ 1 / 2 ^ 55 := fun k hk => (hc k hk).2.1
  have hPe := ePr
  set x := val W with hx
  set Q := 1 / 3 - x / 4 + x ^ 2 / 5 - x ^ 3 / 6 + x ^ 4 / 7 - x ^ 5 / 8 + x ^ 6 / 9 -
    x ^ 7 / 10 + x ^ 8 / 11 with hQ
  have hcoef : |(c 0 + x * P) - Q| ≤ 26 / 100 / 2 ^ 53 := by
    set d : ℕ → ℝ := fun k => c k - (-1) ^ k / (k + 3) with hdd
    have db : ∀ k < 9, |d k| ≤ 1 / 2 ^ 55 := hd
    have e : (c 0 + x * P) - Q = rv x [d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8] := by
      rw [hPe, hQ]; simp only [rv, hdd]; push_cast; ring
    have wl : ∀ (l : List ℝ), (∀ y ∈ l, |y| ≤ 1 / 2 ^ 55) →
        |rv x l| ≤ 1 / 2 ^ 55 * (1 / (1 - Z)) := by
      intro l hl
      have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
      have hZ1' : 0 < 1 - Z := by rw [hZ]; norm_num
      induction l with
      | nil => simp only [rv, abs_zero]; positivity
      | cons y ys ih =>
        have i := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        have hy := hl y (by simp)
        simp only [rv]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have h1 := mul_le_mul hW i (abs_nonneg _) hZ0
        have h2 : 1 / 2 ^ 55 + Z * (1 / 2 ^ 55 * (1 / (1 - Z))) =
            1 / 2 ^ 55 * (1 / (1 - Z)) := by field_simp; ring
        linarith only [h1, h2, hy]
    rw [e]
    refine (wl _ ?_).trans (by rw [hZ]; norm_num)
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact db _ (by norm_num)
  have e : val q - Q = (val q - (val h * x + c 0)) + x * (val h - P) + ((c 0 + x * P) - Q) := by
    ring
  rw [e]
  have h1 : |x * (val h - P)| ≤ Z * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul hW eh' (abs_nonneg _) (by rw [hZ]; positivity)
  have n : (34 : ℝ) / 100 / 2 ^ 53 + Z * (1 / 2 ^ 50) + 26 / 100 / 2 ^ 53 ≤ 62 / 100 / 2 ^ 53 := by
    rw [hZ]; norm_num
  refine le_trans ?_ n
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add eq'' h1)) hcoef)

end Mathri.Lgamma
