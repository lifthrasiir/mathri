/-
The FMA-free binary32 `p1` kernel of `log2f` and `logf` (`Mathri.Log2.F32.P1.NoFma.Fn`):
binary32 products and sums one at a time, `q` (`lqnQ_spec`), and the tails against `w·P(w) + lo`
(`lqnTail2_spec` in base `2`, `lqnTailE_spec` in base `e`), from `Mathri.Log2.lqn_tail_real`.
-/
module

public import Mathri.Log2.F32.P1.NoFma.Table
import Mathri.Log2.F32.P1.NoFma.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A product below `B ≤ 2000`: finite, one rounding. -/
theorem mul_stepN32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin32 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 24 * |val a * val b| + 1 / 2 ^ 150 := by
  have f := mul_fin fa fb (big32 (hB.trans (by linarith only [hB1])))
  have e := mul_err f
  rw [uη32] at e
  exact ⟨f, e⟩

/-- A sum below `B ≤ 2000`: finite, one rounding. -/
theorem add_stepN32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) {B : ℝ}
    (hB : |val a + val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin32 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 24 * |val a + val b| + 1 / 2 ^ 150 := by
  have f := add_fin fa fb (big32 (hB.trans (by linarith only [hB1])))
  have e := (ExecFloat.Binary.abs_toReal_add_sub_le f).trans (halfUlp_le _)
  rw [uη32] at e
  exact ⟨f, e⟩

/-- A rounding within `u·|X| + η` of `X`, `|X| ≤ B`, is at most `2B + 1`. -/
private theorem rnd_le {x X B : ℝ} (h : |x - X| ≤ 1 / 2 ^ 24 * |X| + 1 / 2 ^ 150) (hX : |X| ≤ B) :
    |x| ≤ 2 * B + 1 := by
  have := abs_sub_abs_le_abs_sub x X
  have h0 := abs_nonneg X
  nlinarith only [this, h, hX, h0]

/-- `q = w·(w·C3 + C2) + C1`, each operation rounded. -/
def lqnQ (P : LQ32Words) (w : Binary32) : Binary32 :=
  w * (w * d32 P.c3 + d32 P.c2) + d32 P.c1

/-- **`q`**: within `u` of `Q(w) = C1 + w·(C2 + w·C3)`. -/
theorem lqnQ_spec {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) {w : Binary32} (fw : Fin32 w) (hw : |val w| ≤ 5 / 256) :
    Fin32 (lqnQ P w) ∧
      |val (lqnQ P w) - ((c1 : ℝ) + val w * (c2 + val w * c3))| ≤ 1 / 2 ^ 24 ∧
      |(c1 : ℝ) + val w * (c2 + val w * c3)| ≤ 1 := by
  obtain ⟨-, -, -, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩⟩ := hI.words
  obtain ⟨-, b1, b2', b3⟩ := hI.bnd
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  replace b1 := cast b1; replace b2' := cast b2'; replace b3 := cast b3
  push_cast at b1 b2' b3
  have hb : ∀ {a b : ℝ}, |a| ≤ 5 / 256 → |b| ≤ 16 → |a * b| ≤ 1 := fun ha hb => by
    rw [abs_mul]; have := mul_le_mul ha hb (abs_nonneg _) (by norm_num); linarith only [this]
  unfold lqnQ
  have h3 : |val w * val (d32 P.c3)| ≤ 1 := hb hw (by rw [v3]; linarith only [b3])
  obtain ⟨fa', ea'⟩ := mul_stepN32 fw f3 h3 (by norm_num)
  have ba' := rnd_le ea' h3
  have h2 : |val (w * d32 P.c3) + val (d32 P.c2)| ≤ 4 := by
    have := abs_add_le (val (w * d32 P.c3)) (val (d32 P.c2)); rw [v2] at this ⊢
    linarith only [this, ba', b2']
  obtain ⟨fa, ea⟩ := add_stepN32 fa' f2 h2 (by norm_num)
  have ba := rnd_le ea h2
  have h1 : |val w * val (w * d32 P.c3 + d32 P.c2)| ≤ 1 := hb hw (by linarith only [ba])
  obtain ⟨fq', eq'⟩ := mul_stepN32 fw fa h1 (by norm_num)
  have bq' := rnd_le eq' h1
  have h0 : |val (w * (w * d32 P.c3 + d32 P.c2)) + val (d32 P.c1)| ≤ 4 := by
    have := abs_add_le (val (w * (w * d32 P.c3 + d32 P.c2))) (val (d32 P.c1)); rw [v1] at this ⊢
    linarith only [this, bq', b1]
  obtain ⟨fq, eq⟩ := add_stepN32 fq' f1 h0 (by norm_num)
  rw [v1, v2, v3] at *
  exact ⟨fq, lqn_q_real rfl (by norm_num) hw b1 b2' b3 ea' ea eq' eq⟩

/-- **The tail in base `2`**: `t = RN(RN(w·C0h) + RN(RN(w·C0l) + RN(RN(w2·q) + lo)))`, with the
rounding of `w·C0h` (`εA`) left apart. -/
theorem lqnTail2_spec {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 c0h c0l : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) {wh wl : Nat}
    (hh : Fin32 (d32 wh) ∧ val (d32 wh) = c0h) (hl : Fin32 (d32 wl) ∧ val (d32 wl) = c0l)
    (hs : c0h + c0l = c0) (hlb : |c0l| ≤ 1 / 2 ^ 7) (hhb : |c0h| ≤ 2)
    {w lo : Binary32} (fw : Fin32 w) (flo : Fin32 lo) (hw : |val w| ≤ 5 / 256)
    (hlo : |val lo| ≤ 1) :
    Fin32 (w * d32 wh + (w * d32 wl + (w * w * lqnQ P w + lo))) ∧
      |val (w * d32 wh + (w * d32 wl + (w * w * lqnQ P w + lo))) -
          (val w * hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) + val lo)| ≤
        1 / 2 ^ 24 * |val w * hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) +
          val lo| + 1001 / 1000 * |val (w * d32 wh) - val w * c0h| +
          6 * (1 / 2 ^ 24) * (val w * val w) + 1 / 2 ^ 24 / 32 * |val w| +
          3 * (1 / 2 ^ 24) * |val lo| + 10 * (1 / 2 ^ 150) := by
  obtain ⟨fh, vh⟩ := hh
  obtain ⟨fl, vl⟩ := hl
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  have hlb' := cast hlb; have hhb' := cast hhb
  push_cast at hlb' hhb'
  have hb : ∀ {a b : ℝ}, |a| ≤ 5 / 256 → |b| ≤ 16 → |a * b| ≤ 1 := fun ha hb => by
    rw [abs_mul]; have := mul_le_mul ha hb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fq, eq, hQ⟩ := lqnQ_spec hI fw hw
  have bq : |val (lqnQ P w)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (lqnQ P w)) ((c1 : ℝ) + val w * (c2 + val w * c3))
    linarith only [this, eq, hQ]
  have hww : |val w * val w| ≤ 1 := hb hw (by linarith only [hw])
  obtain ⟨fw2, ew2⟩ := mul_stepN32 fw fw hww (by norm_num)
  have bw2 := rnd_le ew2 hww
  have hp : |val (w * w) * val (lqnQ P w)| ≤ 6 := by
    rw [abs_mul]; have := mul_le_mul bw2 bq (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fp, ep⟩ := mul_stepN32 fw2 fq hp (by norm_num)
  have bp := rnd_le ep hp
  have hm : |val (w * w * lqnQ P w) + val lo| ≤ 14 := by
    have := abs_add_le (val (w * w * lqnQ P w)) (val lo); linarith only [this, bp, hlo]
  obtain ⟨fm, em⟩ := add_stepN32 fp flo hm (by norm_num)
  have bm := rnd_le em hm
  have hB' : |val w * val (d32 wl)| ≤ 1 := hb hw (by rw [vl]; linarith only [hlb'])
  obtain ⟨fB', eB'⟩ := mul_stepN32 fw fl hB' (by norm_num)
  have bB' := rnd_le eB' hB'
  have hB : |val (w * d32 wl) + val (w * w * lqnQ P w + lo)| ≤ 32 := by
    have := abs_add_le (val (w * d32 wl)) (val (w * w * lqnQ P w + lo))
    linarith only [this, bB', bm]
  obtain ⟨fB, eB⟩ := add_stepN32 fB' fm hB (by norm_num)
  have bB := rnd_le eB hB
  have hA : |val w * val (d32 wh)| ≤ 1 := hb hw (by rw [vh]; linarith only [hhb'])
  obtain ⟨fA, eA⟩ := mul_stepN32 fw fh hA (by norm_num)
  have bA := rnd_le eA hA
  have hT : |val (w * d32 wh) + val (w * d32 wl + (w * w * lqnQ P w + lo))| ≤ 70 := by
    have := abs_add_le (val (w * d32 wh)) (val (w * d32 wl + (w * w * lqnQ P w + lo)))
    linarith only [this, bA, bB]
  obtain ⟨ft, et⟩ := add_stepN32 fA fB hT (by norm_num)
  refine ⟨ft, ?_⟩
  rw [vl] at eB'
  have hP : hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) =
      c0h + c0l + val w * ((c1 : ℝ) + val w * (c2 + val w * c3)) := by
    have : (c0 : ℝ) = c0h + c0l := by rw [← hs]; push_cast; ring
    simp only [List.map_cons, List.map_nil, hornR, this]; ring
  rw [hP]
  exact lqn_tail_real rfl (by norm_num) hw hQ eq hlb' (abs_nonneg _) ew2 ep em eB' eB
    (le_refl _) et

theorem mul0_32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) (h : val a * val b = 0) :
    Fin32 (a * b) ∧ val (a * b) = 0 := by
  have f := mul_fin fa fb (by rw [h, abs_zero]; positivity)
  refine ⟨f, ?_⟩
  rw [mul_val f, h]; exact roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))

theorem add0_32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) (h : val a + val b = 0) :
    Fin32 (a + b) ∧ val (a + b) = 0 := by
  have f := add_fin fa fb (by rw [h, abs_zero]; positivity)
  refine ⟨f, ?_⟩
  rw [add_val f, h]; exact roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))

/-- The tail in base `2` at `w = lo = 0`: `0`. -/
theorem lqnTail2_zero {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) {wh wl : Nat} (fh : Fin32 (d32 wh)) (fl : Fin32 (d32 wl))
    {w lo : Binary32} (fw : Fin32 w) (flo : Fin32 lo) (hw : val w = 0) (hlo : val lo = 0) :
    val (w * d32 wh + (w * d32 wl + (w * w * lqnQ P w + lo))) = 0 := by
  obtain ⟨fq, -⟩ := lqnQ_spec hI fw (by rw [hw, abs_zero]; norm_num)
  obtain ⟨f1, v1⟩ := mul0_32 fw fw (by rw [hw, zero_mul])
  obtain ⟨f2, v2⟩ := mul0_32 f1 fq (by rw [v1, zero_mul])
  obtain ⟨f3, v3⟩ := add0_32 f2 flo (by rw [v2, hlo, add_zero])
  obtain ⟨f4, v4⟩ := mul0_32 fw fl (by rw [hw, zero_mul])
  obtain ⟨f5, v5⟩ := add0_32 f4 f3 (by rw [v4, v3, add_zero])
  obtain ⟨f6, v6⟩ := mul0_32 fw fh (by rw [hw, zero_mul])
  exact (add0_32 f6 f5 (by rw [v6, v5, add_zero])).2

/-- The tail in base `e` at `w = lo = 0`: `0`. -/
theorem lqnTailE_zero {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3)
    {w lo : Binary32} (fw : Fin32 w) (flo : Fin32 lo) (hw : val w = 0) (hlo : val lo = 0) :
    val (w + (w * w * lqnQ P w + lo)) = 0 := by
  obtain ⟨fq, -⟩ := lqnQ_spec hI fw (by rw [hw, abs_zero]; norm_num)
  obtain ⟨f1, v1⟩ := mul0_32 fw fw (by rw [hw, zero_mul])
  obtain ⟨f2, v2⟩ := mul0_32 f1 fq (by rw [v1, zero_mul])
  obtain ⟨f3, v3⟩ := add0_32 f2 flo (by rw [v2, hlo, add_zero])
  exact (add0_32 fw f3 (by rw [hw, v3, add_zero])).2

/-- **The tail in base `e`**: `t = RN(w + RN(RN(w2·q) + lo))`, with `C0 = 1`. -/
theorem lqnTailE_spec {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) (hc0 : c0 = 1)
    {w lo : Binary32} (fw : Fin32 w) (flo : Fin32 lo) (hw : |val w| ≤ 5 / 256)
    (hlo : |val lo| ≤ 1) :
    Fin32 (w + (w * w * lqnQ P w + lo)) ∧
      |val (w + (w * w * lqnQ P w + lo)) -
          (val w * hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) + val lo)| ≤
        1 / 2 ^ 24 * |val w * hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) +
          val lo| + 1001 / 1000 * 0 +
          6 * (1 / 2 ^ 24) * (val w * val w) + 1 / 2 ^ 24 / 32 * |val w| +
          3 * (1 / 2 ^ 24) * |val lo| + 10 * (1 / 2 ^ 150) := by
  have hb : ∀ {a b : ℝ}, |a| ≤ 5 / 256 → |b| ≤ 16 → |a * b| ≤ 1 := fun ha hb => by
    rw [abs_mul]; have := mul_le_mul ha hb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fq, eq, hQ⟩ := lqnQ_spec hI fw hw
  have bq : |val (lqnQ P w)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (lqnQ P w)) ((c1 : ℝ) + val w * (c2 + val w * c3))
    linarith only [this, eq, hQ]
  have hww : |val w * val w| ≤ 1 := hb hw (by linarith only [hw])
  obtain ⟨fw2, ew2⟩ := mul_stepN32 fw fw hww (by norm_num)
  have bw2 := rnd_le ew2 hww
  have hp : |val (w * w) * val (lqnQ P w)| ≤ 6 := by
    rw [abs_mul]; have := mul_le_mul bw2 bq (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fp, ep⟩ := mul_stepN32 fw2 fq hp (by norm_num)
  have bp := rnd_le ep hp
  have hm : |val (w * w * lqnQ P w) + val lo| ≤ 14 := by
    have := abs_add_le (val (w * w * lqnQ P w)) (val lo); linarith only [this, bp, hlo]
  obtain ⟨fm, em⟩ := add_stepN32 fp flo hm (by norm_num)
  have bm := rnd_le em hm
  have hT : |val w + val (w * w * lqnQ P w + lo)| ≤ 30 := by
    have := abs_add_le (val w) (val (w * w * lqnQ P w + lo)); linarith only [this, bm, hw]
  obtain ⟨ft, et⟩ := add_stepN32 fw fm hT (by norm_num)
  refine ⟨ft, ?_⟩
  have hP : hornR ([c0, c1, c2, c3].map (fun q : ℚ => (q : ℝ))) (val w) =
      1 + 0 + val w * ((c1 : ℝ) + val w * (c2 + val w * c3)) := by
    simp only [List.map_cons, List.map_nil, hornR, hc0]; push_cast; ring
  rw [hP]
  have eB : |val (w * w * lqnQ P w + lo) - (0 + val (w * w * lqnQ P w + lo))| ≤
      1 / 2 ^ 24 * |0 + val (w * w * lqnQ P w + lo)| + 1 / 2 ^ 150 := by
    rw [zero_add, sub_self, abs_zero]; positivity
  have eB' : |(0 : ℝ) - val w * 0| ≤ 1 / 2 ^ 24 * |val w * 0| + 1 / 2 ^ 150 := by
    rw [mul_zero, sub_zero, abs_zero]; positivity
  have eA : |val w - val w * 1| ≤ 0 := by rw [mul_one, sub_self, abs_zero]
  exact lqn_tail_real rfl (by norm_num) hw hQ eq (by norm_num) (le_refl _) ew2 ep em eB' eB eA et

end Mathri.Log2
