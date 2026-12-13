/-
The tail of the FMA-free binary64 `p1` (`Mathri.Log2.F64.P1.NoFma.Fn`) on binary64 values
(`lq64nTail_spec`): Estrin's scheme with each product rounded before its sum
(`Mathri.Log2.lq64_q_real` with `η = 2^-58`), and `w·C0` split (`Mathri.NoFma.nf_prod2`).
-/
module

public import Mathri.Log2.F64.P1.Kernel
public import Mathri.Log2.F64.P1.NoFma.Err
public import Mathri.Log2.F64.P1.NoFma.Fn
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## One rounding at a time -/

/-- A sum below `B ≤ 2000`: finite, one rounding. -/
private theorem add_step {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (hB : |val a + val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 1075 := by
  have f := add_fin fa fb (big4096 (hB.trans (by linarith only [hB1])))
  have e := rn64 (val a + val b)
  rw [← add_val f] at e
  exact ⟨f, e⟩

/-- A product rounded before its sum, both below `1`. -/
theorem mul_add_step {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {B B' : ℝ}
    (hB : |val a * val b| ≤ B) (hB' : |val a * val b + val c| ≤ B') (hB1 : B ≤ 1) (hB1' : B' ≤ 1) :
    Fin64 (a * b + c) ∧
      |val (a * b + c) - (val a * val b + val c)| ≤
        1 / 2 ^ 53 * |val a * val b + val c| + (2 / 2 ^ 53 * B + 3 / 2 ^ 1075) ∧
      |val (a * b + c)| ≤ B' + 1 / 2 ^ 51 := by
  obtain ⟨fm, em, -⟩ := mul_step fa fb hB (by linarith only [hB1])
  have h0 := abs_nonneg (val a * val b)
  have hb : |val (a * b) + val c| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring]
      at this
    linarith only [this, em, hB, hB', hB1, hB1', h0]
  obtain ⟨fs, es⟩ := add_step fm fc hb (by norm_num)
  have e := two_step (by norm_num) (by norm_num) (by norm_num) em es
  refine ⟨fs, e.trans ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this]
  · have := abs_sub_abs_le_abs_sub (val (a * b + c)) (val a * val b + val c)
    linarith only [this, e, hB, hB', hB1, hB1', h0, abs_nonneg (val a * val b + val c)]

/-! ## The tail -/

/-- The tail `t = p + ((pe) + (w2·q + lo))`, `p + pe ≈ w·C0` split, `q` by Estrin's scheme. -/
def lq64nTail (P : LQ64Words) (w lo : Binary64) : Binary64 :=
  let w2 := w * w
  let w4 := w2 * w2
  let q := w4 * (w2 * d64 P.c7 + (w * d64 P.c6 + d64 P.c5)) +
    (w2 * (w * d64 P.c4 + d64 P.c3) + (w * d64 P.c2 + d64 P.c1))
  let ch := hi (d64 P.c0) 27
  ch * hi w 26 + ((ch * (w - hi w 26) + (d64 P.c0 - ch) * w) + (w2 * q + lo))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The tail**: within `u·|w·P(w) + lo| + 16u·w² + 4u·|lo| + 2^-71·|w| + 2^-185` of
`w·P(w) + lo`. -/
theorem lq64nTail_spec {b2 : Bool} {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst b2 P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {w lo : Binary64} (fw : Fin64 w)
    (flo : Fin64 lo) (hw : |val w| ≤ 1 / 54) (hlo : |val lo| ≤ 1)
    (hw0 : val w = 0 ∨ 1 / 2 ^ 200 ≤ |val w|) :
    Fin64 (lq64nTail P w lo) ∧
      |val (lq64nTail P w lo) - (val w * hornR ([c0, c1, c2, c3, c4, c5, c6, c7].map
        (fun q : ℚ => (q : ℝ))) (val w) + val lo)| ≤
        1 / 2 ^ 53 * |val w * hornR ([c0, c1, c2, c3, c4, c5, c6, c7].map
          (fun q : ℚ => (q : ℝ))) (val w) + val lo| + 16 / 2 ^ 53 * (val w * val w) +
          4 / 2 ^ 53 * |val lo| + |val w| / 2 ^ 71 + 1 / 2 ^ 185 ∧
      (val w = 0 → val lo = 0 → val (lq64nTail P w lo) = 0) := by
  obtain ⟨-, -, ⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩, ⟨f5, v5⟩, ⟨f6, v6⟩, ⟨f7, v7⟩⟩ :=
    hI.words
  obtain ⟨c0l, b0, b1, b2', b3, b4, b5, b6, b7⟩ := hI.bnd
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  have cast' : ∀ {a b : ℚ}, b ≤ |a| → (b : ℝ) ≤ |(a : ℝ)| := fun h => by exact_mod_cast h
  replace c0l := cast' c0l
  replace b0 := cast b0; replace b1 := cast b1; replace b2' := cast b2'; replace b3 := cast b3
  replace b4 := cast b4; replace b5 := cast b5; replace b6 := cast b6; replace b7 := cast b7
  push_cast at c0l b0 b1 b2' b3 b4 b5 b6 b7
  unfold lq64nTail
  dsimp only
  have hw0' := abs_nonneg (val w)
  -- `w2`, `w4`
  have hww : |val w * val w| ≤ 1 / 2916 := by
    rw [abs_mul]; have := mul_le_mul hw hw hw0' (by norm_num); linarith only [this]
  obtain ⟨fw2, ew2, -⟩ := mul_step fw fw hww (by norm_num)
  have bw2 : |val (w * w)| ≤ 1 / 2900 := by
    have := abs_sub_abs_le_abs_sub (val (w * w)) (val w * val w); linarith only [this, ew2, hww]
  have hw22 : |val (w * w) * val (w * w)| ≤ 1 / 2900 ^ 2 := by
    rw [abs_mul]; have := mul_le_mul bw2 bw2 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fw4, ew4, -⟩ := mul_step fw2 fw2 hw22 (by norm_num)
  have bw4 : |val (w * w * (w * w))| ≤ 1 / 2800 ^ 2 := by
    have := abs_sub_abs_le_abs_sub (val (w * w * (w * w))) (val (w * w) * val (w * w))
    linarith only [this, ew4, hw22]
  -- `a1`, `a2`, `a3`
  have bwc : ∀ {c : Binary64} {B : ℝ}, |val c| ≤ B → |val w * val c| ≤ 1 / 54 * B := fun h => by
    rw [abs_mul]; exact mul_le_mul hw h (abs_nonneg _) (by norm_num)
  have bc2 : |val (d64 P.c2)| ≤ 1 / 2 := by rw [v2]; exact b2'
  have bc4 : |val (d64 P.c4)| ≤ 3 / 10 := by rw [v4]; exact b4
  have bc6 : |val (d64 P.c6)| ≤ 1 / 4 := by rw [v6]; exact b6
  have bc7 : |val (d64 P.c7)| ≤ 1 / 4 := by rw [v7]; exact b7
  obtain ⟨fa1, ea1, ba1⟩ := mul_add_step fw f2 f1 (bwc bc2) (B' := 76 / 100)
    (by rw [v2, v1]; have := fma_bound hw b2' b1; linarith only [this]) (by norm_num) (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := mul_add_step fw f4 f3 (bwc bc4) (B' := 39 / 100)
    (by rw [v4, v3]; have := fma_bound hw b4 b3; linarith only [this]) (by norm_num) (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := mul_add_step fw f6 f5 (bwc bc6) (B' := 26 / 100)
    (by rw [v6, v5]; have := fma_bound hw b6 b5; linarith only [this]) (by norm_num) (by norm_num)
  -- `b1`, `b2`
  have bw2c : ∀ {c : Binary64} {B : ℝ}, |val c| ≤ B → 0 ≤ B →
      |val (w * w) * val c| ≤ 1 / 2900 * B := fun h hB => by
    rw [abs_mul]; exact mul_le_mul bw2 h (abs_nonneg _) (by norm_num)
  obtain ⟨fb1, eb1, bb1⟩ := mul_add_step fw2 f7 fa3 (bw2c bc7 (by norm_num))
    (B' := 27 / 100) (by
      rw [v7]; have := fma_bound bw2 b7 ba3; linarith only [this]) (by norm_num) (by norm_num)
  obtain ⟨fb2, eb2, bb2⟩ := mul_add_step fw2 fa2 fa1 (bw2c ba2 (by norm_num))
    (B' := 77 / 100) (by have := fma_bound bw2 ba2 ba1; linarith only [this])
    (by norm_num) (by norm_num)
  -- `q`
  obtain ⟨fq, eq, bq⟩ := mul_add_step fw4 fb1 fb2 (B := 1 / 2800 ^ 2 * (27 / 100 + 1 / 2 ^ 51))
    (B' := 78 / 100) (by
      rw [abs_mul]; exact mul_le_mul bw4 bb1 (abs_nonneg _) (by norm_num))
    (by have := fma_bound bw4 bb1 bb2; linarith only [this]) (by norm_num) (by norm_num)
  have wk : ∀ {x X e : ℝ}, |x - X| ≤ 1 / 2 ^ 53 * |X| + e → e ≤ 1 / 2 ^ 58 →
      |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 58 := fun h he => by linarith only [h, he]
  have wk0 : ∀ {x X : ℝ}, |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 1075 →
      |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 58 := fun h => wk h (by norm_num)
  rw [v1, v2, v3, v4, v5, v6, v7] at *
  obtain ⟨hqe, hQ⟩ := lq64_q_real (u := 1 / 2 ^ 53) (η := 1 / 2 ^ 58) rfl (by norm_num)
    (by norm_num) hw b1 b2' b3 b4 b5 b6 b7 (wk ea1 (by norm_num)) (wk ea2 (by norm_num))
    (wk ea3 (by norm_num)) (wk0 ew2) (wk0 ew4) (wk eb1 (by norm_num)) (wk eb2 (by norm_num))
    (wk eq (by norm_num))
  set Q := (c1 : ℝ) + val w * (c2 + val w * (c3 + val w * (c4 + val w * (c5 + val w * (c6 +
    val w * c7))))) with hQd
  set q := w * w * (w * w) * (w * w * d64 P.c7 + (w * d64 P.c6 + d64 P.c5)) +
    (w * w * (w * d64 P.c4 + d64 P.c3) + (w * d64 P.c2 + d64 P.c1))
  -- `mp`, `m`
  have hmpb : |val (w * w) * val q| ≤ 1 / 2900 := by
    rw [abs_mul]; have := mul_le_mul bw2 bq (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fmp, emp, -⟩ := mul_step fw2 fq hmpb (by norm_num)
  have bmp : |val (w * w * q)| ≤ 1 / 2000 := by
    have := abs_sub_abs_le_abs_sub (val (w * w * q)) (val (w * w) * val q)
    linarith only [this, emp, hmpb]
  obtain ⟨fm, em⟩ := add_step fmp flo (B := 2) (by
    have := abs_add_le (val (w * w * q)) (val lo); linarith only [this, bmp, hlo]) (by norm_num)
  have bm : |val (w * w * q + lo)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (w * w * q + lo)) (val (w * w * q) + val lo)
    have := abs_add_le (val (w * w * q)) (val lo)
    linarith only [this, ‹|val (w * w * q + lo)| - |val (w * w * q) + val lo| ≤ _›, em, bmp, hlo]
  -- `w·C0`, split
  obtain ⟨fp, fpe, hp, hpe⟩ := nf_prod2 f0 fw (by rw [v0]; linarith only [c0l])
    (by rw [v0]; linarith only [b0]) hw0 (by linarith only [hw])
  rw [v0] at hp hpe
  set p := hi (d64 P.c0) 27 * hi w 26
  set pe := hi (d64 P.c0) 27 * (w - hi w 26) + (d64 P.c0 - hi (d64 P.c0) 27) * w
  have hC0w : |(c0 : ℝ)| * |val w| ≤ 1 / 36 := by
    have := mul_le_mul b0 hw (abs_nonneg _) (by norm_num); linarith only [this]
  have bpe : |val pe| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (val pe) ((c0 : ℝ) * val w - val p)
    have h2 : |(c0 : ℝ) * val w - val p| ≤ 1 / 2 ^ 23 * (1 / 36) := by
      have := mul_le_mul_of_nonneg_left hC0w (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 23)
      linarith only [hp, this]
    linarith only [h1, h2, hpe, hC0w]
  have bp : |val p| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (val p) ((c0 : ℝ) * val w)
    rw [abs_sub_comm] at h1
    have h3 : |(c0 : ℝ) * val w| ≤ 1 / 36 := by rw [abs_mul]; exact hC0w
    linarith only [h1, hp, hC0w, h3]
  -- `n`, `t`
  obtain ⟨fn, en⟩ := add_step fpe fm (B := 4) (by
    have := abs_add_le (val pe) (val (w * w * q + lo)); linarith only [this, bpe, bm])
    (by norm_num)
  have bn : |val (pe + (w * w * q + lo))| ≤ 5 := by
    have h1 := abs_sub_abs_le_abs_sub (val (pe + (w * w * q + lo))) (val pe + val (w * w * q + lo))
    have h2 := abs_add_le (val pe) (val (w * w * q + lo))
    linarith only [h1, h2, en, bpe, bm]
  obtain ⟨ft, et⟩ := add_step fp fn (B := 6) (by
    have := abs_add_le (val p) (val (pe + (w * w * q + lo))); linarith only [this, bp, bn])
    (by norm_num)
  refine ⟨ft, ?_, fun hz hl => ?_⟩
  swap
  · -- `w = lo = 0`: every step is zero
    have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
    have vw2 : val (w * w) = 0 := by rw [mul_val fw2, hz, mul_zero, r0]
    have vmp : val (w * w * q) = 0 := by rw [mul_val fmp, vw2, zero_mul, r0]
    have vm : val (w * w * q + lo) = 0 := by rw [add_val fm, vmp, hl, add_zero, r0]
    have vp : val p = 0 := by
      rw [hz, mul_zero, abs_zero, mul_zero, mul_zero, zero_sub, abs_neg] at hp
      exact abs_eq_zero.1 (le_antisymm hp (abs_nonneg _))
    obtain ⟨fch, -, -, hchl, -⟩ := hi_spec f0 (Or.inr (le_trans (by norm_num)
      (by rw [v0]; linarith only [c0l] : (1 / 2 : ℝ) ≤ |val (d64 P.c0)|))) 27 ⟨by norm_num, by norm_num⟩
    obtain ⟨fwh, -, -, -, hwh⟩ := hi_spec fw (Or.inl hz) 26 ⟨by norm_num, by norm_num⟩
    rw [hz, abs_zero] at hwh
    have vwh : val (hi w 26) = 0 := abs_eq_zero.1 (le_antisymm hwh (abs_nonneg _))
    have fd : Fin64 (w - hi w 26) := sub_fin fw fwh (by rw [hz, vwh]; norm_num)
    have vd : val (w - hi w 26) = 0 := by rw [sub_val fd, hz, vwh, sub_zero, r0]
    have fa : Fin64 (hi (d64 P.c0) 27 * (w - hi w 26)) := mul_fin fch fd (by rw [vd]; norm_num)
    have va : val (hi (d64 P.c0) 27 * (w - hi w 26)) = 0 := by rw [mul_val fa, vd, mul_zero, r0]
    have fc : Fin64 (d64 P.c0 - hi (d64 P.c0) 27) := sub_fin f0 fch (big4096 (by
      rw [v0, show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hchl
      rw [v0]; linarith only [hchl, b0]))
    have fb : Fin64 ((d64 P.c0 - hi (d64 P.c0) 27) * w) := mul_fin fc fw (by rw [hz]; norm_num)
    have vb : val ((d64 P.c0 - hi (d64 P.c0) 27) * w) = 0 := by rw [mul_val fb, hz, mul_zero, r0]
    have vpe : val pe = 0 := by rw [add_val fpe, va, vb, add_zero, r0]
    have vn : val (pe + (w * w * q + lo)) = 0 := by rw [add_val fn, vpe, vm, add_zero, r0]
    rw [add_val ft, vp, vn, add_zero, r0]
  have hP : hornR ([c0, c1, c2, c3, c4, c5, c6, c7].map (fun q : ℚ => (q : ℝ))) (val w) =
      c0 + val w * Q := by
    simp only [List.map_cons, List.map_nil, hornR, hQd]; ring
  rw [hP]
  exact lq64n_tail_real (hQ.trans (by norm_num)) b0 ew2 hqe emp em hp hpe en et

end Mathri.Log2
