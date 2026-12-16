/-
The error of the binary64 step that replaces an FMA in `cosh_p2`, `sinh_p2` and `tanh_p2` without
FMA: a rounded product, then a rounded sum, `RN(RN(a·b) + c)`.

* `h2nMadd`: finite, and within `u·|a·b + c| + 2u·|a·b| + 2^-198` of `a·b + c`: the FMA's error
  plus the product's rounding; `h2nMsub` the same for `RN(c - RN(a·b))`.
* `h2nHorner`: one Horner step `m ≈ w·p + c` against `c + s·H` with an error `X` beyond the FMA's;
  `Mathri.Sinh.h2ShP_horner` with `X` added.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **A product, then a sum**, each rounded. -/
theorem h2nMadd {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : 2 * (A * B) + 1 + C ≤ 2 ^ 64) :
    Fin64 (a * b + c) ∧
      |val (a * b + c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| +
          (1 / 2 ^ 52 * |val a * val b| + 1 / 2 ^ 198) ∧
      |val (a * b + c)| ≤ 2 * (2 * (A * B) + 1 + C) + 1 := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hP0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  obtain ⟨fp, ep, ap⟩ := rn_mul ha hb hA hB (by linarith only [hAB, hP0, hC0])
  obtain ⟨fs, es, as⟩ := rn_add fp hc ap hC hAB
  refine ⟨fs, ?_, as⟩
  have ep' := weaken_η ep
  have es' := weaken_η es
  have hab0 := abs_nonneg (val a * val b)
  have hpc : |val (a * b) + val c| ≤ |val a * val b + val c| + |val (a * b) - val a * val b| := by
    have e : val (a * b) + val c = (val a * val b + val c) + (val (a * b) - val a * val b) := by ring
    rw [e]; exact abs_add_le _ _
  have e : val (a * b + c) - (val a * val b + val c) =
      (val (a * b + c) - (val (a * b) + val c)) + (val (a * b) - val a * val b) := by ring
  rw [e]
  have h1 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
  have h2 := mul_le_mul_of_nonneg_left hpc (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  have h5 := mul_le_mul_of_nonneg_left ep' (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  have h7 : 1 / 9007199254740992 * (1 / 9007199254740992 * |val a * val b|) ≤
      1 / 9007199254740992 * |val a * val b| :=
    mul_le_mul_of_nonneg_left (show 1 / 9007199254740992 * |val a * val b| ≤
      |val a * val b| by linarith only [hab0]) (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  linarith only [h1, h2, h5, h7, es', ep', hab0]

/-- **A product, then a difference**, each rounded. -/
theorem h2nMsub {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : C + (2 * (A * B) + 1) ≤ 2 ^ 64) :
    Fin64 (c - a * b) ∧
      |val (c - a * b) - (val c - val a * val b)| ≤
        1 / 9007199254740992 * |val c - val a * val b| +
          (1 / 2 ^ 52 * |val a * val b| + 1 / 2 ^ 198) ∧
      |val (c - a * b)| ≤ 2 * (C + (2 * (A * B) + 1)) + 1 := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hP0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  obtain ⟨fp, ep, ap⟩ := rn_mul ha hb hA hB (by linarith only [hAB, hP0, hC0])
  obtain ⟨fs, es, as⟩ := rn_sub hc fp hC ap hAB
  refine ⟨fs, ?_, as⟩
  have ep' := weaken_η ep
  have es' := weaken_η es
  have hab0 := abs_nonneg (val a * val b)
  have hpc : |val c - val (a * b)| ≤ |val c - val a * val b| + |val (a * b) - val a * val b| := by
    have e : val c - val (a * b) = (val c - val a * val b) - (val (a * b) - val a * val b) := by
      ring
    rw [e]; exact abs_sub _ _
  have e : val (c - a * b) - (val c - val a * val b) =
      (val (c - a * b) - (val c - val (a * b))) - (val (a * b) - val a * val b) := by ring
  rw [e]
  have h1 := abs_sub (val (c - a * b) - (val c - val (a * b))) (val (a * b) - val a * val b)
  have h2 := mul_le_mul_of_nonneg_left hpc (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  have h5 := mul_le_mul_of_nonneg_left ep' (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  have h7 : 1 / 9007199254740992 * (1 / 9007199254740992 * |val a * val b|) ≤
      1 / 9007199254740992 * |val a * val b| :=
    mul_le_mul_of_nonneg_left (show 1 / 9007199254740992 * |val a * val b| ≤
      |val a * val b| by linarith only [hab0]) (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  linarith only [h1, h2, h5, h7, es', ep', hab0]

/-- **One Horner step** `m ≈ w·p + c` against `c + s·H`, `w` within `δ` of `s`, `p` within `e` of
`H`, `m` within the FMA's error plus `X`. -/
theorem h2nHorner {w s c p H m e δ Hb cb Rw X : ℝ} (hw : |w - s| ≤ δ) (hwR : |w| ≤ Rw)
    (hH : |H| ≤ Hb) (hp : |p - H| ≤ e) (hc : |c| ≤ cb)
    (hm : |m - (w * p + c)| ≤ 1 / 9007199254740992 * |w * p + c| + X) :
    |m - (c + s * H)| ≤ Rw * e + 1 / 9007199254740992 * (cb + Rw * Hb + Rw * e) + X + δ * Hb := by
  have h1 : |w * p - w * H| ≤ Rw * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hwR hp (abs_nonneg _) ((abs_nonneg w).trans hwR)
  have h2 : |w * H| ≤ Rw * Hb := pm hwR hH
  have h3 : |(w - s) * H| ≤ δ * Hb := pm hw hH
  have h4 : |w * p + c| ≤ cb + Rw * Hb + Rw * e := by
    have e' : w * p + c = c + w * H + (w * p - w * H) := by ring
    rw [e']
    have := abs_add_le (c + w * H) (w * p - w * H)
    have := abs_add_le c (w * H)
    linarith only [this, ‹|c + w * H + (w * p - w * H)| ≤ _›, h1, h2, hc]
  have e' : m - (c + s * H) = (m - (w * p + c)) + (w * p - w * H) + (w - s) * H := by ring
  rw [e']
  have := abs_add_le ((m - (w * p + c)) + (w * p - w * H)) ((w - s) * H)
  have := abs_add_le (m - (w * p + c)) (w * p - w * H)
  have h5 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  linarith only [this, ‹|m - (w * p + c) + (w * p - w * H) + (w - s) * H| ≤ _›, hm, h1, h3, h5]

end Mathri.Sinh
