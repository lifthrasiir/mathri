/-
The binary32 `p1` kernel of `log2f` and `logf` (`Mathri.Log2.F32.P1.Fn`): the obligations of an
instance (`LQ32Inst`), binary32 roundings one at a time, and the tail
`t = fma(w, C0, fma(w·w, q, lo))` against `w·P(w) + lo` (`lq32Tail_spec`).

The instance's obligations: the words decode, `CH + CL ≈ log_b 2` (`lq32BaseOK`), the tables
(`lq32TabOK`), and the fit `C0 + C1·w + C2·w² + C3·w³` within `3·2^-27` of the series of
`log(1 + w)/(L·w)` to degree `7` on `[-9/512, 5/256]`, checked by `interval`
(`Mathri.Log2.p1Approx`).
-/
module

public import Mathri.Log2.F32.P1.Fn
public import Mathri.Log2.F32.P1.Table
import Mathri.Log2.F32.P1.Err
public import Mathri.Log2.P1.Poly
public import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance, in base `b2`, with the values of its words. -/
structure LQ32Inst (b2 : Bool) (P : LQ32Words) (ch cl c0 c1 c2 c3 : ℚ) : Prop where
  dec : (F32.decodes P.wCH ch && F32.decodes P.wCL cl && F32.decodes P.c0 c0 &&
      F32.decodes P.c1 c1 && F32.decodes P.c2 c2 &&
    F32.decodes P.c3 c3) = true
  base : lq32BaseOK b2 ch cl = true
  bnd : |c0| ≤ 3 / 2 ∧ |c1| ≤ 3 / 4 ∧ |c2| ≤ 1 / 2 ∧ |c3| ≤ 3 / 8
  tab : lq32TabOK b2 P.R P.Lh P.Ll = true
  poly : ∀ w ∈ Set.Icc (-(9 / 512) : ℝ) (5 / 256),
    |hornR (subCoefs ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (logCoefs (baseL b2) 0 8)) w| ≤
      3 / 2 ^ 27

/-- The words of an instance: finite, of their values. -/
theorem LQ32Inst.words {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) :
    (Fin32 (d32 P.wCH) ∧ val (d32 P.wCH) = ch) ∧ (Fin32 (d32 P.wCL) ∧ val (d32 P.wCL) = cl) ∧
      (Fin32 (d32 P.c0) ∧ val (d32 P.c0) = c0) ∧ (Fin32 (d32 P.c1) ∧ val (d32 P.c1) = c1) ∧
      (Fin32 (d32 P.c2) ∧ val (d32 P.c2) = c2) ∧ (Fin32 (d32 P.c3) ∧ val (d32 P.c3) = c3) := by
  have h := hI.dec
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨F32.of_decodes h1, F32.of_decodes h2, F32.of_decodes h3, F32.of_decodes h4,
      F32.of_decodes h5, F32.of_decodes h6⟩

/-! ## One rounding at a time -/

theorem big32 {v : ℝ} (h : |v| ≤ 4096) : |v| ≤ 2 ^ (127 : ℤ) :=
  h.trans (by norm_num)

theorem uη32 {X : ℝ} : u * X + η = 1 / 2 ^ 24 * X + 1 / 2 ^ 150 := by norm_num

/-- An FMA below `B ≤ 2000`: finite, one rounding, at most `2B + 1`. -/
theorem fma_step32 {a b c : Binary32} (fa : Fin32 a) (fb : Fin32 b) (fc : Fin32 c) {B : ℝ}
    (hB : |val a * val b + val c| ≤ B) (hB1 : B ≤ 2000) :
    Fin32 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 24 * |val a * val b + val c| + 1 / 2 ^ 150 ∧
      |val (ExecFloat.Binary.fma a b c)| ≤ 2 * B + 1 := by
  have f := fma_fin fa fb fc (big32 (hB.trans (by linarith only [hB1])))
  have e := fma_err f
  rw [uη32] at e
  refine ⟨f, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c)
  have h0 := abs_nonneg (val a * val b + val c)
  nlinarith only [this, e, hB, h0]

/-- A product below `B ≤ 2000`: finite, one rounding, at most `2B + 1`. -/
private theorem mul_step32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin32 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 24 * |val a * val b| + 1 / 2 ^ 150 ∧
      |val (a * b)| ≤ 2 * B + 1 := by
  have f := mul_fin fa fb (big32 (hB.trans (by linarith only [hB1])))
  have e := mul_err f
  rw [uη32] at e
  refine ⟨f, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
  have h0 := abs_nonneg (val a * val b)
  nlinarith only [this, e, hB, h0]

/-- `|a·b + c|` from bounds of the operands. -/
private theorem fma_bound32 {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b + c| ≤ A * B + C := by
  have := abs_add_le (a * b) c
  rw [abs_mul] at this
  have := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith only [this, abs_add_le (a * b) c, abs_mul a b, hc]

/-! ## The grid near `1` -/

/-- A grid point in `[1/2, 3/2]`, less `1`, is a multiple of `2^-24` with fewer than 24 bits. -/
private theorem near1_int32 {z : ℝ} (hg : OnGrid z) (h : |z - 1| ≤ 1 / 4) :
    ∃ n : ℤ, z - 1 = n * 2 ^ (-24 : ℤ) ∧ |n| < 2 ^ 24 := by
  have h1 := abs_le.1 h
  obtain ⟨n, hn⟩ := exists_int_of_le hg (-1) (by
    rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (-1 : ℤ) - 23 = -24 by norm_num] at hn
  refine ⟨n - 2 ^ 24, ?_, ?_⟩
  · rw [hn, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; push_cast; ring
  have e : ((n - 2 ^ 24 : ℤ) : ℝ) = 2 ^ 24 * (z - 1) := by
    rw [hn, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; push_cast; ring
  have : |((n - 2 ^ 24 : ℤ) : ℝ)| < 2 ^ 24 := by
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)]
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2 ^ 24); linarith only [this]
  exact_mod_cast this

/-- A grid point within `1/4` of `1`, less `1`, is a grid point. -/
theorem near1_sub_grid32 {z : ℝ} (hg : OnGrid z) (h : |z - 1| ≤ 1 / 4) : OnGrid (z - 1) := by
  obtain ⟨n, hn, hb⟩ := near1_int32 hg h
  rw [hn]; exact onGrid_of_int n _ hb (by norm_num)

/-- A grid point within `1/4` of `1` other than `1` is at least `2^-24` from it. -/
theorem near1_grid32 {z : ℝ} (hg : OnGrid z) (h : |z - 1| ≤ 1 / 4) (hne : z ≠ 1) :
    1 / 2 ^ 24 ≤ |z - 1| := by
  obtain ⟨n, hn, -⟩ := near1_int32 hg h
  have h0 : n ≠ 0 := by
    rintro rfl; apply hne; linarith only [hn, show ((0 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) = 0 by simp]
  rw [hn, abs_mul, ← Int.cast_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ)),
    show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
  have : (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by have := Int.one_le_abs h0; exact_mod_cast this
  linarith only [mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)]

/-! ## The tail -/

/-- The tail `t = fma(w, C0, fma(w2, q, lo))`, `q` by Horner's scheme. -/
def lq32Tail (P : LQ32Words) (w lo : Binary32) : Binary32 :=
  ExecFloat.Binary.fma w (d32 P.c0) (ExecFloat.Binary.fma (w * w)
    (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d32 P.c3) (d32 P.c2)) (d32 P.c1)) lo)

set_option maxHeartbeats 1000000 in
/-- **The tail**: within `u·|w·P(w) + lo| + 4.1u·w² + 1.1u·|lo| + 4η` of `w·P(w) + lo`. -/
theorem lq32Tail_spec {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) {w lo : Binary32} (fw : Fin32 w)
    (flo : Fin32 lo) (hw : |val w| ≤ 5 / 256) (hlo : |val lo| ≤ 1) :
    Fin32 (lq32Tail P w lo) ∧
      |val (lq32Tail P w lo) - (val w * hornR ([c0, c1, c2, c3].map
        (fun q : ℚ => (q : ℝ))) (val w) + val lo)| ≤
        1 / 2 ^ 24 * |val w * hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) +
          val lo| + (3 * (1 / 2 ^ 24) + 11 / 10 * (1 / 2 ^ 24)) * (val w * val w) +
          11 / 10 * (1 / 2 ^ 24) * |val lo| + 4 * (1 / 2 ^ 150) := by
  obtain ⟨-, -, ⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩⟩ := hI.words
  obtain ⟨b0, b1, b2', b3⟩ := hI.bnd
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  replace b0 := cast b0; replace b1 := cast b1; replace b2' := cast b2'; replace b3 := cast b3
  push_cast at b0 b1 b2' b3
  unfold lq32Tail
  obtain ⟨fw2, ew2, bw2⟩ := mul_step32 fw fw (B := 1 / 2500) (by
    rw [abs_mul]; have := mul_le_mul hw hw (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  obtain ⟨fa, ea, ba⟩ := fma_step32 fw f3 f2 (B := 1) (by
    rw [v3, v2]; have := fma_bound32 hw b3 b2'; linarith only [this]) (by norm_num)
  obtain ⟨fq, eq, -⟩ := fma_step32 fw fa f1 (B := 10) (by
    rw [v1]; have := fma_bound32 hw ba b1; linarith only [this]) (by norm_num)
  rw [v1, v2, v3] at *
  obtain ⟨hqe, hQ⟩ := lq32_q_real (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) rfl (by norm_num) hw b1 b2'
    b3 ea eq
  set Q := (c1 : ℝ) + val w * (c2 + val w * c3) with hQd
  have hq1 : |val (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d32 P.c3) (d32 P.c2))
      (d32 P.c1))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma w
      (ExecFloat.Binary.fma w (d32 P.c3) (d32 P.c2)) (d32 P.c1))) Q
    linarith only [hqe, hQ, this]
  obtain ⟨fm, em, bm⟩ := fma_step32 fw2 fq flo (B := 10) (by
    have := fma_bound32 bw2 hq1 hlo; linarith only [this]) (by norm_num)
  obtain ⟨ft, et, -⟩ := fma_step32 fw f0 fm (B := 100) (by
    rw [v0]; have := fma_bound32 hw b0 bm; linarith only [this]) (by norm_num)
  rw [v0] at et
  refine ⟨ft, ?_⟩
  have hP : hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) = c0 + val w * Q := by
    simp only [List.map_cons, List.map_nil, hornR, hQd]; ring
  rw [hP]
  exact p1_tail (by norm_num) (by norm_num) (by norm_num) hQ (by norm_num) (by norm_num) ew2 hqe
    em et

end Mathri.Log2
