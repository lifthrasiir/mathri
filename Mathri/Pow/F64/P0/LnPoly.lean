/-
The tail polynomial of the natural-logarithm body of `pow_p0` (`Mathri.Pow.F64.Ln.pfP`) and the series it
stands for.

* `pf_poly`: on `|w| ≤ 1/255`, `p = pfP(w, RN(w²))` within `2^-52` of
  `pfPex w = 1/3 - w/4 + w²/5 - w³/6 + w⁴/7 - w⁵/8 + w⁶/9`;
* `pf_log_series`: `log(1 + w)` within `|w|^10/(1 - |w|)` of `w - w²/2 + w³·pfPex w`.
-/
module

public import Mathri.Pow.F64.P0.LnFn
public import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The tail of `log(1 + w)`: `(log(1 + w) - w + w²/2)/w³` up to degree 6. -/
noncomputable def pfPex (w : ℝ) : ℝ :=
  1 / 3 - w / 4 + w ^ 2 / 5 - w ^ 3 / 6 + w ^ 4 / 7 - w ^ 5 / 8 + w ^ 6 / 9

theorem pf_log_series {w : ℝ} (hw : |w| < 1) :
    |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 * pfPex w)| ≤ |w| ^ 10 / (1 - |w|) := by
  have h := Mathri.Real.log_one_add_taylor hw 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 3; unfold pfPex; ring

/-- `|x - y| ≤ a` from bounds on both sides. -/
private theorem abs_sub_le_of {x y a : ℝ} (h1 : x - y ≤ a) (h2 : y - x ≤ a) : |x - y| ≤ a :=
  abs_le.2 ⟨by linarith only [h2], h1⟩

theorem cP : (Fin64 (d64 wP0) ∧ val (d64 wP0) = (6004799503160661 / 18014398509481984 : ℚ)) ∧
    (Fin64 (d64 wP1') ∧ val (d64 wP1') = (-1 / 4 : ℚ)) ∧
    (Fin64 (d64 wP2) ∧ val (d64 wP2) = (3602879701896397 / 18014398509481984 : ℚ)) ∧
    (Fin64 (d64 wP3) ∧ val (d64 wP3) = (-6004799503160661 / 36028797018963968 : ℚ)) ∧
    (Fin64 (d64 wP4) ∧ val (d64 wP4) = (2573485501354569 / 18014398509481984 : ℚ)) ∧
    (Fin64 (d64 wP5) ∧ val (d64 wP5) = (-1 / 8 : ℚ)) ∧
    (Fin64 (d64 wP6) ∧ val (d64 wP6) = (2001599834386887 / 18014398509481984 : ℚ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel)⟩

/-- `|c0 + w·c1| ≤ |c0| + |c1|/255` on `|w| ≤ 1/255`. -/
private theorem abs_lin {w c0 c1 a b : ℝ} (hw : |w| ≤ 1 / 255) (h0 : |c0| ≤ a) (h1 : |c1| ≤ b) :
    |c0 + w * c1| ≤ a + b / 255 := by
  have := abs_add_le c0 (w * c1)
  rw [abs_mul] at this
  have := mul_le_mul hw h1 (abs_nonneg c1) (by norm_num)
  linarith

/-- `|w²·g| ≤ |g|/65025` on `|w²| ≤ 1/65025`. -/
private theorem abs_sq_mul {w2 g G : ℝ} (hw : |w2| ≤ 1 / 65025) (hg : |g| ≤ G) :
    |w2 * g| ≤ G / 65025 := by
  rw [abs_mul]; have := mul_le_mul hw hg (abs_nonneg g) (by norm_num); linarith

/-- One step `RN(w·c1 + c0)`, `c0 + w·c1` within `ε` of `g0 + w·g1`. -/
private theorem pf_lin {wh c1 c0 : Binary64} (fw : Fin64 wh) (f1 : Fin64 c1) (f0 : Fin64 c0)
    (hwb : |val wh| ≤ 1 / 255) {g0 g1 : ℝ} (h1 : |val c1 - g1| ≤ 1 / 2 ^ 55)
    (h0 : |val c0 - g0| ≤ 1 / 2 ^ 55) (hg0 : |g0| ≤ 1 / 3) (hg1 : |g1| ≤ 1 / 4) :
    Fin64 (ExecFloat.Binary.fma wh c1 c0) ∧
      |val (ExecFloat.Binary.fma wh c1 c0) - (g0 + val wh * g1)| ≤ 3 / 2 ^ 55 ∧
      |val (ExecFloat.Binary.fma wh c1 c0)| ≤ 34 / 100 := by
  have hW := abs_nonneg (val wh)
  have b1 : |val c1| ≤ 1 / 2 := by have := abs_le_of_sub h1; linarith only [this, hg1]
  have b0 : |val c0| ≤ 1 / 2 := by have := abs_le_of_sub h0; linarith only [this, hg0]
  obtain ⟨f, e, -⟩ := rn_fma fw f1 f0 hwb b1 b0 (by norm_num)
  have e' := weaken_η e
  have hp : |val wh * val c1 - val wh * g1| ≤ 1 / 255 * (1 / 2 ^ 55) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hwb h1 (abs_nonneg _) (by norm_num)
  have hp2 : |val wh * g1| ≤ 1 / 255 * (1 / 4) := by
    rw [abs_mul]; exact mul_le_mul hwb hg1 (abs_nonneg _) (by norm_num)
  have hz : |val wh * val c1 + val c0| ≤ 1 / 3 + 1 / 1000 := by
    have := abs_add_le (val wh * val c1) (val c0)
    have := abs_le_of_sub hp
    linarith only [this, ‹|val wh * val c1 + val c0| ≤ _›, hp2, b0, h0, hg0, abs_le_of_sub h0]
  refine ⟨f, ?_, ?_⟩
  · have e2 : val (ExecFloat.Binary.fma wh c1 c0) - (g0 + val wh * g1) =
        (val (ExecFloat.Binary.fma wh c1 c0) - (val wh * val c1 + val c0)) +
          (val wh * val c1 - val wh * g1) + (val c0 - g0) := by ring
    rw [e2]
    have := abs_add_le ((val (ExecFloat.Binary.fma wh c1 c0) - (val wh * val c1 + val c0)) +
      (val wh * val c1 - val wh * g1)) (val c0 - g0)
    have := abs_add_le (val (ExecFloat.Binary.fma wh c1 c0) - (val wh * val c1 + val c0))
      (val wh * val c1 - val wh * g1)
    linarith only [this, ‹|_ + (val c0 - g0)| ≤ _›, e', hz, hp, h0]
  · have := abs_le_of_sub e'; linarith only [this, hz]

/-- **The tail polynomial** on `|w| ≤ 1/255`: within `2^-52` of `pfPex w`, below `0.34`. -/
theorem pf_poly {wh : Binary64} (fw : Fin64 wh) (hwb : |val wh| ≤ 1 / 255) :
    Fin64 (wh * wh) ∧ Fin64 (pfP wh (wh * wh)) ∧
      |val (pfP wh (wh * wh)) - pfPex (val wh)| ≤ 1 / 2 ^ 52 ∧
      |val (pfP wh (wh * wh))| ≤ 34 / 100 := by
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩, ⟨f5, v5⟩, ⟨f6, v6⟩⟩ := cP
  set w := val wh with hwd
  have hW := abs_nonneg w
  have hw2 : |w * w| ≤ 1 / 65025 := by
    rw [abs_mul]; have := mul_le_mul hwb hwb hW (by norm_num); linarith only [this]
  -- `rr`
  obtain ⟨frr, err, -⟩ := rn_mul fw fw hwb hwb (by norm_num)
  have err' := weaken_η err
  have hrr : |val (wh * wh) - w * w| ≤ 1 / 2 ^ 68 := by linarith only [err', hw2]
  have brr : |val (wh * wh)| ≤ 1 / 65000 := by
    have := abs_le_of_sub hrr; linarith only [this, hw2]
  -- `w4`
  obtain ⟨fw4, ew4, -⟩ := rn_mul frr frr brr brr (by norm_num)
  have ew4' := weaken_η ew4
  have hw4 : |val (wh * wh) * val (wh * wh) - (w * w) * (w * w)| ≤
      1 / 2 ^ 68 * (1 / 65000) + 1 / 65025 * (1 / 2 ^ 68) := err_mul hrr hrr hw2 brr
  have bw4p : |val (wh * wh) * val (wh * wh)| ≤ 1 / 65000 * (1 / 65000) := by
    rw [abs_mul]; exact mul_le_mul brr brr (abs_nonneg _) (by norm_num)
  have hw4' : |val (wh * wh * (wh * wh)) - (w * w) * (w * w)| ≤ 1 / 2 ^ 80 := by
    have := abs_sub_le (val (wh * wh * (wh * wh))) (val (wh * wh) * val (wh * wh))
      ((w * w) * (w * w))
    linarith only [this, ew4', hw4, bw4p]
  have bw4 : |val (wh * wh * (wh * wh))| ≤ 1 / 2 ^ 31 := by
    have := abs_le_of_sub ew4'; linarith only [this, bw4p]
  -- the linear steps
  have dc : ∀ (q : ℚ) (g : ℝ), (q : ℝ) = g → |(q : ℝ) - g| ≤ 1 / 2 ^ 55 := by
    intro q g h; rw [h, sub_self, abs_zero]; positivity
  obtain ⟨ff1, ef1, bf1⟩ := pf_lin fw f1 f0 hwb (g0 := 1 / 3) (g1 := -1 / 4)
    (by rw [v1]; exact dc _ _ (by push_cast; ring))
    (by rw [v0]; push_cast; rw [abs_le]; constructor <;> norm_num) (by norm_num) (by norm_num)
  obtain ⟨ff2, ef2, bf2⟩ := pf_lin fw f3 f2 hwb (g0 := 1 / 5) (g1 := -1 / 6)
    (by rw [v3]; push_cast; rw [abs_le]; constructor <;> norm_num)
    (by rw [v2]; push_cast; rw [abs_le]; constructor <;> norm_num) (by norm_num) (by norm_num)
  obtain ⟨ff3, ef3, bf3⟩ := pf_lin fw f5 f4 hwb (g0 := 1 / 7) (g1 := -1 / 8)
    (by rw [v5]; exact dc _ _ (by push_cast; ring))
    (by rw [v4]; push_cast; rw [abs_le]; constructor <;> norm_num) (by norm_num) (by norm_num)
  set F1 := ExecFloat.Binary.fma wh (d64 wP1') (d64 wP0)
  set F2 := ExecFloat.Binary.fma wh (d64 wP3) (d64 wP2)
  set F3 := ExecFloat.Binary.fma wh (d64 wP5) (d64 wP4)
  -- `A = RN(rr·P6 + F3)`
  have h6 : |val (d64 wP6) - 1 / 9| ≤ 1 / 2 ^ 55 := by
    rw [v6]; push_cast; rw [abs_le]; constructor <;> norm_num
  have b6 : |val (d64 wP6)| ≤ 1 / 8 := by rw [v6]; push_cast; rw [abs_le]; constructor <;> norm_num
  obtain ⟨fA, eA, -⟩ := rn_fma frr f6 ff3 brr b6 bf3 (by norm_num)
  have eA' := weaken_η eA
  have hA6 : |val (wh * wh) * val (d64 wP6) - (w * w) * (1 / 9)| ≤
      1 / 2 ^ 68 * (1 / 8) + 1 / 65025 * (1 / 2 ^ 55) := err_mul hrr h6 hw2 b6
  have bA6 : |val (wh * wh) * val (d64 wP6)| ≤ 1 / 65000 * (1 / 8) := by
    rw [abs_mul]; exact mul_le_mul brr b6 (abs_nonneg _) (by norm_num)
  set A := ExecFloat.Binary.fma (wh * wh) (d64 wP6) F3
  have hAx : |val A - ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8)))| ≤ 5 / 2 ^ 55 := by
    have hz : |val (wh * wh) * val (d64 wP6) + val F3| ≤ 35 / 100 := by
      have := abs_add_le (val (wh * wh) * val (d64 wP6)) (val F3); linarith only [this, bA6, bf3]
    have e : val A - ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8))) =
        (val A - (val (wh * wh) * val (d64 wP6) + val F3)) +
          (val (wh * wh) * val (d64 wP6) - (w * w) * (1 / 9)) + (val F3 - (1 / 7 + w * (-1 / 8))) := by
      ring
    rw [e]
    have := abs_add_le ((val A - (val (wh * wh) * val (d64 wP6) + val F3)) +
      (val (wh * wh) * val (d64 wP6) - (w * w) * (1 / 9))) (val F3 - (1 / 7 + w * (-1 / 8)))
    have := abs_add_le (val A - (val (wh * wh) * val (d64 wP6) + val F3))
      (val (wh * wh) * val (d64 wP6) - (w * w) * (1 / 9))
    linarith only [this, ‹|_ + (val F3 - _)| ≤ _›, eA', hz, hA6, ef3]
  have bA : |val A| ≤ 15 / 100 := by
    have := abs_le_of_sub hAx
    have a1 := abs_lin (c0 := 1 / 7) (c1 := -1 / 8) (a := 1 / 7) (b := 1 / 8) hwb (by norm_num) (by norm_num)
    have a2 := abs_sq_mul (g := 1 / 9) (G := 1 / 9) hw2 (by norm_num)
    have := abs_add_le ((w * w) * (1 / 9)) (1 / 7 + w * (-1 / 8))
    linarith only [this, ‹|val A| ≤ _›, a1, a2]
  -- `B = RN(rr·F2 + F1)`
  obtain ⟨fB, eB, -⟩ := rn_fma frr ff2 ff1 brr bf2 bf1 (by norm_num)
  have eB' := weaken_η eB
  have hB2 : |val (wh * wh) * val F2 - (w * w) * (1 / 5 + w * (-1 / 6))| ≤
      1 / 2 ^ 68 * (34 / 100) + 1 / 65025 * (3 / 2 ^ 55) := err_mul hrr ef2 hw2 bf2
  have bB2 : |val (wh * wh) * val F2| ≤ 1 / 65000 * (34 / 100) := by
    rw [abs_mul]; exact mul_le_mul brr bf2 (abs_nonneg _) (by norm_num)
  set B := ExecFloat.Binary.fma (wh * wh) F2 F1
  have hBx : |val B - ((w * w) * (1 / 5 + w * (-1 / 6)) + (1 / 3 + w * (-1 / 4)))| ≤
      5 / 2 ^ 55 := by
    have hz : |val (wh * wh) * val F2 + val F1| ≤ 35 / 100 := by
      have := abs_add_le (val (wh * wh) * val F2) (val F1); linarith only [this, bB2, bf1]
    have e : val B - ((w * w) * (1 / 5 + w * (-1 / 6)) + (1 / 3 + w * (-1 / 4))) =
        (val B - (val (wh * wh) * val F2 + val F1)) +
          (val (wh * wh) * val F2 - (w * w) * (1 / 5 + w * (-1 / 6))) +
          (val F1 - (1 / 3 + w * (-1 / 4))) := by ring
    rw [e]
    have := abs_add_le ((val B - (val (wh * wh) * val F2 + val F1)) +
      (val (wh * wh) * val F2 - (w * w) * (1 / 5 + w * (-1 / 6)))) (val F1 - (1 / 3 + w * (-1 / 4)))
    have := abs_add_le (val B - (val (wh * wh) * val F2 + val F1))
      (val (wh * wh) * val F2 - (w * w) * (1 / 5 + w * (-1 / 6)))
    linarith only [this, ‹|_ + (val F1 - _)| ≤ _›, eB', hz, hB2, ef1]
  have hBe : |(w * w) * (1 / 5 + w * (-1 / 6)) + (1 / 3 + w * (-1 / 4))| ≤ 3345 / 10000 := by
    have a1 := abs_lin (c0 := 1 / 3) (c1 := -1 / 4) (a := 1 / 3) (b := 1 / 4) hwb (by norm_num) (by norm_num)
    have a2 := abs_lin (c0 := 1 / 5) (c1 := -1 / 6) (a := 1 / 5) (b := 1 / 6) hwb (by norm_num) (by norm_num)
    have a3 := abs_sq_mul hw2 a2
    have := abs_add_le ((w * w) * (1 / 5 + w * (-1 / 6))) (1 / 3 + w * (-1 / 4))
    linarith only [this, a1, a2, a3]
  have bB : |val B| ≤ 34 / 100 := by
    have := abs_le_of_sub hBx; linarith only [this, hBe]
  -- `p = RN(w4·A + B)`
  obtain ⟨fp, ep, -⟩ := rn_fma fw4 fA fB bw4 bA bB (by norm_num)
  have ep' := weaken_η ep
  have hpA : |val (wh * wh * (wh * wh)) * val A -
      ((w * w) * (w * w)) * ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8)))| ≤
      1 / 2 ^ 80 * (15 / 100) + 1 / 2 ^ 31 * (5 / 2 ^ 55) := by
    have hX : |(w * w) * (w * w)| ≤ 1 / 2 ^ 31 := by
      rw [abs_mul]; have := mul_le_mul hw2 hw2 (abs_nonneg _) (by norm_num); linarith only [this]
    exact err_mul hw4' hAx hX bA
  have bpA : |val (wh * wh * (wh * wh)) * val A| ≤ 1 / 2 ^ 31 * (15 / 100) := by
    rw [abs_mul]; exact mul_le_mul bw4 bA (abs_nonneg _) (by norm_num)
  have hz : |val (wh * wh * (wh * wh)) * val A + val B| ≤ 34 / 100 + 1 / 2 ^ 30 := by
    have := abs_add_le (val (wh * wh * (wh * wh)) * val A) (val B); linarith only [this, bpA, bB]
  have hP : pfP wh (wh * wh) = ExecFloat.Binary.fma (wh * wh * (wh * wh)) A B := rfl
  rw [hP]
  have eP : pfPex w = ((w * w) * (w * w)) * ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8))) +
      ((w * w) * (1 / 5 + w * (-1 / 6)) + (1 / 3 + w * (-1 / 4))) := by unfold pfPex; ring
  refine ⟨frr, fp, ?_, ?_⟩
  · rw [eP]
    have e : val (ExecFloat.Binary.fma (wh * wh * (wh * wh)) A B) -
        (((w * w) * (w * w)) * ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8))) +
          ((w * w) * (1 / 5 + w * (-1 / 6)) + (1 / 3 + w * (-1 / 4)))) =
        (val (ExecFloat.Binary.fma (wh * wh * (wh * wh)) A B) -
          (val (wh * wh * (wh * wh)) * val A + val B)) +
        (val (wh * wh * (wh * wh)) * val A -
          ((w * w) * (w * w)) * ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8)))) +
        (val B - ((w * w) * (1 / 5 + w * (-1 / 6)) + (1 / 3 + w * (-1 / 4)))) := by ring
    rw [e]
    have := abs_add_le ((val (ExecFloat.Binary.fma (wh * wh * (wh * wh)) A B) -
          (val (wh * wh * (wh * wh)) * val A + val B)) +
        (val (wh * wh * (wh * wh)) * val A -
          ((w * w) * (w * w)) * ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8)))))
      (val B - ((w * w) * (1 / 5 + w * (-1 / 6)) + (1 / 3 + w * (-1 / 4))))
    have := abs_add_le (val (ExecFloat.Binary.fma (wh * wh * (wh * wh)) A B) -
          (val (wh * wh * (wh * wh)) * val A + val B))
        (val (wh * wh * (wh * wh)) * val A -
          ((w * w) * (w * w)) * ((w * w) * (1 / 9) + (1 / 7 + w * (-1 / 8))))
    linarith only [this, ‹|_ + (val B - _)| ≤ _›, ep', hz, hpA, hBx]
  · have := abs_le_of_sub ep'
    have h1 : |val (wh * wh * (wh * wh)) * val A + val B| ≤ 3355 / 10000 := by
      have := abs_add_le (val (wh * wh * (wh * wh)) * val A) (val B)
      have hb := abs_le_of_sub hBx
      linarith only [this, bpA, hb, hBe]
    linarith only [this, h1]

/-- `log(1 + w + ζ)` against the series in `w` and the first terms in `ζ`. -/
theorem pf_logz {w ζ : ℝ} (hw : |w| ≤ 1 / 255) (hz : |ζ| ≤ 1 / 2 ^ 52) :
    |Real.log (1 + w + ζ) - (w - w ^ 2 / 2 + w ^ 3 * pfPex w + ζ * (1 - w + w ^ 2))| ≤
      |w| / 2 ^ 67 + |ζ| / 2 ^ 50 := by
  have hW := abs_nonneg w
  have hZ := abs_nonneg ζ
  have ha : 0 < 1 + w := by have := neg_abs_le w; linarith only [this, hw]
  have ha' : 254 / 255 ≤ 1 + w := by have := neg_abs_le w; linarith only [this, hw]
  set t := ζ / (1 + w) with ht
  have htb : |t| ≤ |ζ| * (255 / 254) := by
    rw [ht, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    have := mul_le_mul_of_nonneg_left ha' (mul_nonneg hZ (by norm_num : (0 : ℝ) ≤ 255 / 254))
    linarith only [this]
  have ht1 : |t| ≤ 1 / 2 ^ 51 := by linarith only [htb, hz]
  have hsplit : Real.log (1 + w + ζ) = Real.log (1 + w) + Real.log (1 + t) := by
    rw [← Real.log_mul ha.ne' (by have := neg_abs_le t; linarith only [this, ht1])]
    congr 1; rw [ht]; field_simp
  -- `log(1 + w)`
  have h1 := pf_log_series (w := w) (by linarith only [hw])
  have hp9 : |w| ^ 10 ≤ |w| * (1 / 255) ^ 9 := by
    rw [show |w| ^ 10 = |w| * |w| ^ 9 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hw 9) hW
  have h1' : |w| ^ 10 / (1 - |w|) ≤ |w| / 2 ^ 71 := by
    rw [div_le_iff₀ (by linarith only [hw])]
    have : |w| * (1 - |w|) ≥ |w| * (254 / 255) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw]) hW
    nlinarith only [hp9, this, hW]
  -- `log(1 + t)`
  have h2 := Mathri.Real.log_one_add_taylor (w := t) (by linarith only [ht1]) 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero,
    div_one] at h2
  have h2' : |t| ^ 2 / (1 - |t|) ≤ |ζ| / 2 ^ 50 := by
    rw [div_le_iff₀ (by linarith only [ht1])]
    have e1 : |t| ^ 2 ≤ |ζ| * (255 / 254) * (1 / 2 ^ 51) := by
      rw [sq]; exact mul_le_mul htb ht1 (abs_nonneg _) (by positivity)
    have e2 : |ζ| / 2 ^ 50 * (1 - |t|) ≥ |ζ| / 2 ^ 50 * (9 / 10) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht1]) (by positivity)
    linarith only [e1, e2, hZ]
  -- `t` against `ζ·(1 - w + w²)`
  have h3 : t - ζ * (1 - w + w ^ 2) = -(ζ * w ^ 3 / (1 + w)) := by
    rw [ht]; field_simp; ring
  have h3' : |ζ * w ^ 3 / (1 + w)| ≤ |w| * (6 / 10) / 2 ^ 67 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_mul, abs_pow]
    have hw2 : |w| ^ 2 ≤ (1 / 255) ^ 2 := pow_le_pow_left₀ hW hw 2
    have h4 : |ζ| * |w| ^ 2 ≤ 1 / 2 ^ 52 * (1 / 255) ^ 2 :=
      mul_le_mul hz hw2 (sq_nonneg _) (by positivity)
    have h5 : |w| * (|ζ| * |w| ^ 2) ≤ |w| * (1 / 2 ^ 52 * (1 / 255) ^ 2) :=
      mul_le_mul_of_nonneg_left h4 hW
    have h6 : |w| * (6 / 10) / 2 ^ 67 * (254 / 255) ≤ |w| * (6 / 10) / 2 ^ 67 * (1 + w) :=
      mul_le_mul_of_nonneg_left ha' (by positivity)
    have e3 : |ζ| * |w| ^ 3 = |w| * (|ζ| * |w| ^ 2) := by ring
    rw [e3]; linarith only [h5, h6, hW]
  rw [hsplit]
  have e : Real.log (1 + w) + Real.log (1 + t) -
      (w - w ^ 2 / 2 + w ^ 3 * pfPex w + ζ * (1 - w + w ^ 2)) =
      (Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 * pfPex w)) + (Real.log (1 + t) - t) +
        (t - ζ * (1 - w + w ^ 2)) := by ring
  rw [e, h3]
  have := abs_add_le ((Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 * pfPex w)) +
    (Real.log (1 + t) - t)) (-(ζ * w ^ 3 / (1 + w)))
  have := abs_add_le (Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 * pfPex w)) (Real.log (1 + t) - t)
  rw [abs_neg] at *
  linarith only [this, ‹|_ + -(ζ * w ^ 3 / (1 + w))| ≤ _›, h1, h1', h2, h2', h3', hZ, hW]

end Mathri.Pow.F64.Ln
