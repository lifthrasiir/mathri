/-
The fast path of the binary64 `log2_p1` and `log_p1` (`Mathri.Log2.F64.P1.Fn`) against `log_b x`:
within `2` ulp on every positive normal `x` (`lq64Fast_spec`), with no axiom.

The instance's obligations (`LQ64Inst`): the words decode, `CH + CL ≈ log_b 2` (`lq64BaseOK`), the
tables (`lq64TabOK`), and the fit `C0 + C1·w + … + C7·w^7` within `2^-55` of the series of
`log(1 + w)/(L·w)` to degree `10` on `[-1/69, 1/54]`, checked by `interval` (`Mathri.Log2.p1Approx`).

With `x = 2^k·z` and `1 + w* = z·R`, `w = RN(w*)` and `log_b x = k·log_b 2 + λ + log(1 + w*)/L`:

* `R = 1`, `k = 0` (near `1`): `w = w*`, `s = lo = 0`, the result is `t` (`lq64_one_real`);
* otherwise `|log_b x|` is at least `1/71` (`k = 0`, the interval `1/70` away from `1`) or `0.26·|k|`
  (`k ≠ 0`), the sum `s + t` is within `0.99u·|log_b x|` (`lq64_gen_real`), and so is the result
  within `2u·|log_b x|` (`Mathri.Log2.p1_round`).
-/
import Mathri.Log2.F64.P1.Fn
import Mathri.Log2.F64.P1.Table
import Mathri.Log2.F64.P1.Err
import Mathri.Log2.P1.Poly
import Mathri.Log2.F64.Red

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance, in base `b2`, with the values of its words. -/
structure LQ64Inst (b2 : Bool) (P : LQ64Words) (ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) : Prop where
  dec : (decodes P.wCH ch && decodes P.wCL cl && decodes P.c0 c0 && decodes P.c1 c1 &&
    decodes P.c2 c2 && decodes P.c3 c3 && decodes P.c4 c4 && decodes P.c5 c5 && decodes P.c6 c6 &&
    decodes P.c7 c7) = true
  base : lq64BaseOK b2 ch cl = true
  bnd : |c0| ≤ 3 / 2 ∧ |c1| ≤ 3 / 4 ∧ |c2| ≤ 1 / 2 ∧ |c3| ≤ 3 / 8 ∧ |c4| ≤ 3 / 10 ∧ |c5| ≤ 1 / 4 ∧
    |c6| ≤ 1 / 4 ∧ |c7| ≤ 1 / 4
  tab : lq64TabOK b2 P.R P.Lh P.Ll = true
  poly : ∀ w ∈ Set.Icc (-(1 / 69) : ℝ) (1 / 54),
    |hornR (subCoefs ([c0, c1, c2, c3, c4, c5, c6, c7].map (fun q : ℚ => (q : ℝ)))
      (logCoefs (baseL b2) 0 11)) w| ≤ 1 / 2 ^ 55

/-! ## One rounding at a time -/

set_option maxRecDepth 8000 in
theorem rn64 (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1075 := by
  have := roundAt_err z
  rwa [show u = 1 / 2 ^ 53 by norm_num, show η = 1 / 2 ^ 1075 by norm_num] at this

theorem big4096 {v : ℝ} (h : |v| ≤ 4096) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

/-- An FMA below `B ≤ 2000`: finite, one rounding, at most `2B + 1`. -/
theorem fma_step {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {B : ℝ}
    (hB : |val a * val b + val c| ≤ B) (hB1 : B ≤ 2000) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 53 * |val a * val b + val c| + 1 / 2 ^ 1075 ∧
      |val (ExecFloat.Binary.fma a b c)| ≤ 2 * B + 1 := by
  have f := fma_fin fa fb fc (big4096 (hB.trans (by linarith only [hB1])))
  have e := rn64 (val a * val b + val c)
  rw [← fma_val f] at e
  refine ⟨f, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c)
  have h0 := abs_nonneg (val a * val b + val c)
  nlinarith only [this, e, hB, h0]

/-- A product below `B ≤ 2000`: finite, one rounding, at most `2B + 1`. -/
theorem mul_step {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 1075 ∧
      |val (a * b)| ≤ 2 * B + 1 := by
  have f := mul_fin fa fb (big4096 (hB.trans (by linarith only [hB1])))
  have e := rn64 (val a * val b)
  rw [← mul_val f] at e
  refine ⟨f, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
  have h0 := abs_nonneg (val a * val b)
  nlinarith only [this, e, hB, h0]

/-- `|a·b + c|` from bounds of the operands. -/
theorem fma_bound {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b + c| ≤ A * B + C := by
  have := abs_add_le (a * b) c
  rw [abs_mul] at this
  have := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith

/-! ## The real numbers -/

/-- `log_b x = k·log_b 2 + λ + log(1 + w*)/L`, for `x = z·2^k` and `1 + w* = z·r`. -/
theorem lq_decomp {X z r L : ℝ} {k : ℤ} (hz : 0 < z) (hr : 0 < r) (hX : z * 2 ^ k = X) :
    Real.log X / L = k * (Real.log 2 / L) + -Real.log r / L + Real.log (1 + (z * r - 1)) / L := by
  rw [← hX, Real.log_mul hz.ne' (zpow_ne_zero k (by norm_num)), Real.log_zpow,
    show 1 + (z * r - 1) = z * r by ring, Real.log_mul hz.ne' hr.ne']
  ring

/-- `|log z|` on `[0.7, 1.41]`. -/
theorem abs_log_le {z : ℝ} (h1 : 7 / 10 ≤ z) (h2 : z ≤ 141 / 100) : |Real.log z| ≤ 43 / 100 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds (by linarith only [h1] : (0 : ℝ) < z)
  have : 1 / z ≤ 143 / 100 := by rw [div_le_iff₀ (by linarith only [h1])]; nlinarith
  rw [abs_le]; constructor <;> linarith only [l1, this, h2, l2]

/-- `|log z|` at least `1/71` at `1/70` or more from `1`. -/
theorem abs_log_far {z : ℝ} (h0 : 0 < z) (h : z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z) :
    1 / 71 ≤ |Real.log z| := by
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds h0
  rcases h with h | h
  · rw [abs_of_neg (by linarith only [l2, h])]; linarith only [l2, h]
  · have : 1 / z ≤ 70 / 71 := by rw [div_le_iff₀ h0]; nlinarith
    rw [abs_of_pos (by linarith only [l1, this])]
    linarith only [l1, this]

/-- `|log(1 + w)|` at least `54/55·|w|` for `|w| ≤ 1/54`. -/
theorem abs_log_one_add_ge {w : ℝ} (hw : |w| ≤ 1 / 54) : 54 / 55 * |w| ≤ |Real.log (1 + w)| := by
  obtain ⟨n1, n2⟩ := abs_le.1 hw
  obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds (by linarith only [n1] : (0 : ℝ) < 1 + w)
  rcases le_or_gt 0 w with h | h
  · have e : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
    rw [e] at l1
    have : 54 / 55 * w ≤ w / (1 + w) := by
      rw [le_div_iff₀ (by linarith only [h])]; nlinarith
    rw [abs_of_nonneg h]; exact this.trans (l1.trans (le_abs_self _))
  · rw [abs_of_neg h, abs_of_nonpos (by linarith only [l2, h] : Real.log (1 + w) ≤ 0)]
    linarith only [l2, h]

/-- `|log(1 + w)|` at most `|w|/(1 - 1/54)` for `|w| ≤ 1/54`. -/
theorem abs_log_one_add_le' {w : ℝ} (hw : |w| ≤ 1 / 54) :
    |Real.log (1 + w)| ≤ |w| / (1 - 1 / 54) := by
  have := log_one_add_sub (a := w) (b := 0) hw (by simp) (by norm_num)
  simpa using this

/-- A grid point within `1/54` of `1`, less `1`, is a grid point. -/
theorem near1_sub_grid {z : ℝ} (hg : OnGrid z) (h : |z - 1| ≤ 1 / 54) : OnGrid (z - 1) := by
  have h1 := abs_le.1 h
  obtain ⟨n, hn⟩ := exists_int_of_le hg (-1) (by
    rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (-1 : ℤ) - 52 = -53 by norm_num, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
  refine ⟨n - 2 ^ 53, -53, ?_, ?_, by norm_num⟩
  · rw [hn, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; push_cast; ring
  · have e : ((n - 2 ^ 53 : ℤ) : ℝ) = 2 ^ 53 * (z - 1) := by rw [hn]; push_cast; ring
    have : |((n - 2 ^ 53 : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 53)]
      have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2 ^ 53); linarith only [this]
    exact_mod_cast this

/-! ## The tail -/

/-- The tail `t = fma(w, C0, fma(w2, q, lo))`, `q` by Estrin's scheme. -/
def lq64Tail (P : LQ64Words) (w lo : Binary64) : Binary64 :=
  let w2 := w * w
  let w4 := w2 * w2
  let q := ExecFloat.Binary.fma w4
    (ExecFloat.Binary.fma w2 (d64 P.c7) (ExecFloat.Binary.fma w (d64 P.c6) (d64 P.c5)))
    (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma w (d64 P.c4) (d64 P.c3))
      (ExecFloat.Binary.fma w (d64 P.c2) (d64 P.c1)))
  ExecFloat.Binary.fma w (d64 P.c0) (ExecFloat.Binary.fma w2 q lo)

/-- The words of an instance: finite, of their values. -/
theorem LQ64Inst.words {b2 : Bool} {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst b2 P ch cl c0 c1 c2 c3 c4 c5 c6 c7) :
    (Fin64 (d64 P.wCH) ∧ val (d64 P.wCH) = ch) ∧ (Fin64 (d64 P.wCL) ∧ val (d64 P.wCL) = cl) ∧
      (Fin64 (d64 P.c0) ∧ val (d64 P.c0) = c0) ∧ (Fin64 (d64 P.c1) ∧ val (d64 P.c1) = c1) ∧
      (Fin64 (d64 P.c2) ∧ val (d64 P.c2) = c2) ∧ (Fin64 (d64 P.c3) ∧ val (d64 P.c3) = c3) ∧
      (Fin64 (d64 P.c4) ∧ val (d64 P.c4) = c4) ∧ (Fin64 (d64 P.c5) ∧ val (d64 P.c5) = c5) ∧
      (Fin64 (d64 P.c6) ∧ val (d64 P.c6) = c6) ∧ (Fin64 (d64 P.c7) ∧ val (d64 P.c7) = c7) := by
  have h := hI.dec
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨F64.of_decodes h1, F64.of_decodes h2, F64.of_decodes h3, F64.of_decodes h4,
    F64.of_decodes h5, F64.of_decodes h6, F64.of_decodes h7, F64.of_decodes h8, F64.of_decodes h9,
    F64.of_decodes h10⟩

set_option maxHeartbeats 1000000 in
/-- **The tail**: within `u·|w·P(w) + lo| + 6.3u·w² + 1.1u·|lo| + 4η` of `w·P(w) + lo`. -/
theorem lq64Tail_spec {b2 : Bool} {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst b2 P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {w lo : Binary64} (fw : Fin64 w)
    (flo : Fin64 lo) (hw : |val w| ≤ 1 / 54) (hlo : |val lo| ≤ 1) :
    Fin64 (lq64Tail P w lo) ∧
      |val (lq64Tail P w lo) - (val w * hornR ([c0, c1, c2, c3, c4, c5, c6, c7].map
        (fun q : ℚ => (q : ℝ))) (val w) + val lo)| ≤
        1 / 2 ^ 53 * |val w * hornR ([c0, c1, c2, c3, c4, c5, c6, c7].map
          (fun q : ℚ => (q : ℝ))) (val w) + val lo| +
          (3 * (1 / 2 ^ 53) + 11 / 10 * (3 / 2 ^ 53)) * (val w * val w) +
          11 / 10 * (1 / 2 ^ 53) * |val lo| + 4 * (1 / 2 ^ 1075) := by
  obtain ⟨-, -, ⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩, ⟨f5, v5⟩, ⟨f6, v6⟩, ⟨f7, v7⟩⟩ :=
    hI.words
  obtain ⟨b0, b1, b2', b3, b4, b5, b6, b7⟩ := hI.bnd
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  replace b0 := cast b0; replace b1 := cast b1; replace b2' := cast b2'; replace b3 := cast b3
  replace b4 := cast b4; replace b5 := cast b5; replace b6 := cast b6; replace b7 := cast b7
  push_cast at b0 b1 b2' b3 b4 b5 b6 b7
  unfold lq64Tail
  -- `w2`, `w4`
  obtain ⟨fw2, ew2, bw2⟩ := mul_step fw fw (B := 1 / 2916) (by
    rw [abs_mul]; have := mul_le_mul hw hw (abs_nonneg _) (by norm_num); linarith only [this]) (by norm_num)
  obtain ⟨fw4, ew4, -⟩ := mul_step fw2 fw2 (B := 2) (by
    rw [abs_mul]; have := mul_le_mul bw2 bw2 (abs_nonneg _) (by norm_num); linarith only [this]) (by norm_num)
  -- `a1`, `a2`, `a3`
  obtain ⟨fa1, ea1, ba1⟩ := fma_step fw f2 f1 (B := 1) (by
    rw [v2, v1]; have := fma_bound hw b2' b1; linarith only [this]) (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := fma_step fw f4 f3 (B := 1) (by
    rw [v4, v3]; have := fma_bound hw b4 b3; linarith only [this]) (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := fma_step fw f6 f5 (B := 1) (by
    rw [v6, v5]; have := fma_bound hw b6 b5; linarith only [this]) (by norm_num)
  -- `b1`, `b2`
  obtain ⟨fb1, eb1, bb1⟩ := fma_step fw2 f7 fa3 (B := 10) (by
    rw [v7]; have := fma_bound bw2 b7 ba3; linarith only [this]) (by norm_num)
  obtain ⟨fb2, eb2, bb2⟩ := fma_step fw2 fa2 fa1 (B := 10) (by
    have := fma_bound bw2 ba2 ba1; linarith only [this]) (by norm_num)
  -- `q`
  obtain ⟨fq, eq, -⟩ := fma_step fw4 fb1 fb2 (B := 200) (by
    have h4 : |val (w * w * (w * w))| ≤ 5 := by
      have := abs_sub_abs_le_abs_sub (val (w * w * (w * w))) (val (w * w) * val (w * w))
      have hb : |val (w * w) * val (w * w)| ≤ 2 := by
        rw [abs_mul]; have := mul_le_mul bw2 bw2 (abs_nonneg _) (by norm_num); linarith only [this]
      nlinarith [abs_nonneg (val (w * w) * val (w * w))]
    have := fma_bound h4 bb1 bb2; linarith only [this]) (by norm_num)
  rw [v1, v2, v3, v4, v5, v6, v7] at *
  obtain ⟨hqe, hQ⟩ := lq64_q_real (u := 1 / 2 ^ 53) (η := 1 / 2 ^ 1075) rfl (by norm_num)
    (by norm_num) hw b1 b2' b3 b4 b5 b6 b7 ea1 ea2 ea3 ew2 ew4 eb1 eb2 eq
  set Q := (c1 : ℝ) + val w * (c2 + val w * (c3 + val w * (c4 + val w * (c5 + val w * (c6 +
    val w * c7))))) with hQd
  have hq1 : |val (ExecFloat.Binary.fma (w * w * (w * w))
      (ExecFloat.Binary.fma (w * w) (d64 P.c7) (ExecFloat.Binary.fma w (d64 P.c6) (d64 P.c5)))
      (ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (d64 P.c4) (d64 P.c3))
        (ExecFloat.Binary.fma w (d64 P.c2) (d64 P.c1))))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma (w * w * (w * w))
      (ExecFloat.Binary.fma (w * w) (d64 P.c7) (ExecFloat.Binary.fma w (d64 P.c6) (d64 P.c5)))
      (ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (d64 P.c4) (d64 P.c3))
        (ExecFloat.Binary.fma w (d64 P.c2) (d64 P.c1))))) Q
    linarith only [hqe, hQ, this]
  -- `m`, `t`
  obtain ⟨fm, em, bm⟩ := fma_step fw2 fq flo (B := 10) (by
    have := fma_bound bw2 hq1 hlo; linarith only [this]) (by norm_num)
  obtain ⟨ft, et, -⟩ := fma_step fw f0 fm (B := 100) (by
    rw [v0]; have := fma_bound hw b0 bm; linarith only [this]) (by norm_num)
  rw [v0] at et
  refine ⟨ft, ?_⟩
  have hP : hornR ([c0, c1, c2, c3, c4, c5, c6, c7].map (fun q : ℚ => (q : ℝ))) (val w) =
      c0 + val w * Q := by
    simp only [List.map_cons, List.map_nil, hornR, hQd]; ring
  rw [hP]
  exact p1_tail (by norm_num) (by norm_num) (by norm_num) (hQ.trans (by norm_num)) (by norm_num)
    (by norm_num) ew2 hqe em et

end Mathri.Log2
