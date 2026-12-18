/-
The middle of log2's body without FMA (`Mathri.Log2.l64Mid0`): Estrin's scheme for `q` within `2^-53`
(`l64_horner`), then `lo` and `tl` on named steps (`l64Lo`, `l64Tl`), each one rounding; so the
middle keeps `L64MidOK` (`l64Mid0_ok`).
-/
module

public import Mathri.Log2.F64.Kernel
import Mathri.F64.Err
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Horner's scheme -/

private theorem l64_hstep_real {w c a A m s : ℝ} (hw : |w| ≤ 1 / 255) (hc : |c| ≤ 1 / 2)
    (hA : |A| ≤ 51 / 100) (ha : |a - A| ≤ 1 / 2 ^ 53) (em : RE m (w * a)) (es : RE s (c + m)) :
    |s - (c + w * A)| ≤ 1 / 2 ^ 53 ∧ |c + w * A| ≤ 51 / 100 := by
  have hab : |a| ≤ 52 / 100 := by have := abs_le_of_sub ha; linarith only [hA, this]
  have hwa : |w * a| ≤ 1 / 255 * (52 / 100) := pm hw hab
  obtain ⟨em', bm⟩ := fk_err em hwa
  have hcm : |c + m| ≤ 1 / 2 + (1 / 255 * (52 / 100) + 1 / 9007199254740992 * (1 / 255 * (52 / 100)) +
      1 / 2 ^ 200) := fk_abs_add hc bm
  obtain ⟨es', -⟩ := fk_err es hcm
  have hwA : |w * (a - A)| ≤ 1 / 255 * (1 / 2 ^ 53) := pm hw ha
  have hwA' : |w * A| ≤ 1 / 255 * (51 / 100) := pm hw hA
  constructor
  · have e : s - (c + w * A) = (s - (c + m)) + (m - w * a) + w * (a - A) := by ring
    rw [e]
    have := abs_add_le ((s - (c + m)) + (m - w * a)) (w * (a - A))
    have := abs_add_le (s - (c + m)) (m - w * a)
    linarith
  · have := fk_abs_add hc hwA'; linarith only [this]

private theorem l64_hstep {w c a : Binary64} {A : ℝ} (fw : Fin64 w) (fc : Fin64 c) (fa : Fin64 a)
    (hw : |val w| ≤ 1 / 255) (hc : |val c| ≤ 1 / 2) (hA : |A| ≤ 51 / 100)
    (ha : |val a - A| ≤ 1 / 2 ^ 53) :
    Fin64 (c + w * a) ∧ |val (c + w * a) - (val c + val w * A)| ≤ 1 / 2 ^ 53 ∧
      |val c + val w * A| ≤ 51 / 100 := by
  have hab : |val a| ≤ 52 / 100 := by have := abs_le_of_sub ha; linarith only [hA, this]
  obtain ⟨g1, e1, a1⟩ := rn_mul fw fa hw hab (by norm_num)
  obtain ⟨g2, e2, -⟩ := rn_add fc g1 hc a1 (by norm_num)
  exact ⟨g2, l64_hstep_real hw hc hA ha (weaken_η e1) (weaken_η e2)⟩

/-- **Estrin evaluation** of `q`, within `2^-53` of `hornR` at `wh`. -/
private theorem l64_horner {w c3 c4 c5 c6 c7 c8 c9 : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 255)
    (f3 : Fin64 c3) (f4 : Fin64 c4) (f5 : Fin64 c5) (f6 : Fin64 c6) (f7 : Fin64 c7)
    (f8 : Fin64 c8) (f9 : Fin64 c9) (b3 : |val c3| ≤ 1 / 2) (b4 : |val c4| ≤ 1 / 2)
    (b5 : |val c5| ≤ 1 / 2) (b6 : |val c6| ≤ 1 / 2) (b7 : |val c7| ≤ 1 / 2) (b8 : |val c8| ≤ 1 / 2)
    (b9 : |val c9| ≤ 1 / 2) :
    let w2 := w * w
    let w4 := w2 * w2
    let q := c3 + (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))
    Fin64 q ∧
      |val q - hornR [val c3, val c4, val c5, val c6, val c7, val c8, val c9] (val w)| ≤ 1 / 2 ^ 53 := by
  intro w2 w4 q
  have h1u : (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 := by norm_num
  -- w2 = w * w
  obtain ⟨fw2, ew2, aw2⟩ := rn_mul fw fw hw hw (by norm_num)
  have ew2' : |val w2 - val w ^ 2| ≤ 1 / 2 ^ 68 := by
    have := weaken_η ew2; have h1 := pm hw hw; rw [sq]
    linarith only [this, h1, h1u]
  have hw2ex : |val w ^ 2| ≤ 1 / 65025 := by rw [sq]; have := pm hw hw; linarith only [this]
  have hw2a : |val w2| ≤ 1 / 64000 := by have := abs_le_of_sub ew2'; linarith only [this, hw2ex]
  -- w4 = w2 * w2
  obtain ⟨fw4, ew4, -⟩ := rn_mul fw2 fw2 hw2a hw2a (by norm_num)
  have ew4' : |val w4 - val w ^ 4| ≤ 1 / 2 ^ 81 := by
    have h1 := weaken_η ew4
    have h2 := pm hw2a hw2a
    have h3 : |val w2 * val w2 - val w ^ 4| ≤ 1 / 2 ^ 82 := by
      have eq1 : val w2 * val w2 - val w ^ 4 = (val w2 - val w ^ 2) * (val w2 + val w ^ 2) := by ring
      rw [eq1]
      have hs := abs_add_le (val w2) (val w ^ 2)
      have hp := pm ew2' (show |val w2 + val w ^ 2| ≤ 1 / 32000 by linarith only [hs, hw2a, hw2ex])
      linarith only [hp]
    have eq2 : val w4 - val w ^ 4 = (val w4 - val w2 * val w2) + (val w2 * val w2 - val w ^ 4) := by ring
    rw [eq2]; refine (abs_add_le _ _).trans ?_; linarith only [h1, h2, h3, h1u]
  have hw4ex : |val w ^ 4| ≤ 1 / 4000000000 := by
    have := pm hw2ex hw2ex; rw [show val w ^ 2 * val w ^ 2 = val w ^ 4 by ring] at this
    linarith only [this]
  have hw4a : |val w4| ≤ 1 / 3900000000 := by have := abs_le_of_sub ew4'; linarith only [this, hw4ex]
  -- t56 = c5 + w * c6
  obtain ⟨ft56, et56, at56⟩ := l64_hstep fw f5 f6 hw b5 (b6.trans (by norm_num)) (by simp)
  have ht56a : |val (c5 + w * c6)| ≤ 52 / 100 := by have := abs_le_of_sub et56; linarith only [this, at56]
  -- t78 = c7 + w * c8
  obtain ⟨ft78, et78, at78⟩ := l64_hstep fw f7 f8 hw b7 (b8.trans (by norm_num)) (by simp)
  have ht78a : |val (c7 + w * c8)| ≤ 52 / 100 := by have := abs_le_of_sub et78; linarith only [this, at78]
  -- m9 = w2 * c9, t79 = t78 + m9
  obtain ⟨fm9, em9, -⟩ := rn_mul fw2 f9 hw2a b9 (by norm_num)
  have em9' : |val (w2 * c9) - val w ^ 2 * val c9| ≤ 1 / 2 ^ 68 := by
    have h1 := weaken_η em9; have h2 := pm hw2a b9; have h3 := pm ew2' b9
    have eq1 : val (w2 * c9) - val w ^ 2 * val c9 =
        (val (w2 * c9) - val w2 * val c9) + (val w2 - val w ^ 2) * val c9 := by ring
    rw [eq1]; refine (abs_add_le _ _).trans ?_; linarith only [h1, h2, h3, h1u]
  have hm9a : |val (w2 * c9)| ≤ 1 / 120000 := by
    have := abs_le_of_sub em9'; have h2 := pm hw2ex b9; linarith only [this, h2]
  obtain ⟨ft79, et79, -⟩ := rn_add ft78 fm9 ht78a hm9a (by norm_num)
  have et79' : |val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9)| ≤ 2 / 2 ^ 53 := by
    have h1 := weaken_η et79; have h2 := abs_add_le (val (c7 + w * c8)) (val (w2 * c9))
    have eq1 : val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9) =
        (val ((c7 + w * c8) + w2 * c9) - (val (c7 + w * c8) + val (w2 * c9))) +
        (val (c7 + w * c8) - (val c7 + val w * val c8)) +
        (val (w2 * c9) - val w ^ 2 * val c9) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val ((c7 + w * c8) + w2 * c9) - (val (c7 + w * c8) + val (w2 * c9))) +
        (val (c7 + w * c8) - (val c7 + val w * val c8))) (val (w2 * c9) - val w ^ 2 * val c9)
    have ht2 := abs_add_le (val ((c7 + w * c8) + w2 * c9) - (val (c7 + w * c8) + val (w2 * c9)))
        (val (c7 + w * c8) - (val c7 + val w * val c8))
    linarith only [ht1, ht2, h1, h2, ht78a, hm9a, et78, em9', h1u]
  have ht79a : |val ((c7 + w * c8) + w2 * c9)| ≤ 53 / 100 := by
    have := abs_le_of_sub et79'
    have h1 := abs_add_le (val c7 + val w * val c8) (val w ^ 2 * val c9)
    have h2 := pm hw2ex b9
    linarith only [this, h1, at78, h2]
  -- m1 = w2 * t56
  obtain ⟨fm1, em1, -⟩ := rn_mul fw2 ft56 hw2a ht56a (by norm_num)
  have em1' : |val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6)| ≤ 1 / 2 ^ 66 := by
    have h1 := weaken_η em1; have h2 := pm hw2a ht56a; have h3 := pm ew2' ht56a; have h4 := pm hw2ex et56
    have eq1 : val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6) =
        (val (w2 * (c5 + w * c6)) - val w2 * val (c5 + w * c6)) +
        (val w2 - val w ^ 2) * val (c5 + w * c6) +
        val w ^ 2 * (val (c5 + w * c6) - (val c5 + val w * val c6)) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w2 * (c5 + w * c6)) - val w2 * val (c5 + w * c6)) +
        (val w2 - val w ^ 2) * val (c5 + w * c6)) (val w ^ 2 * (val (c5 + w * c6) - (val c5 + val w * val c6)))
    have ht2 := abs_add_le (val (w2 * (c5 + w * c6)) - val w2 * val (c5 + w * c6))
        ((val w2 - val w ^ 2) * val (c5 + w * c6))
    linarith only [ht1, ht2, h1, h2, h3, h4, h1u]
  have hm1a : |val (w2 * (c5 + w * c6))| ≤ 1 / 120000 := by
    have := abs_le_of_sub em1'; have h2 := pm hw2ex at56; linarith only [this, h2]
  -- m2 = w4 * t79
  obtain ⟨fm2, em2, -⟩ := rn_mul fw4 ft79 hw4a ht79a (by norm_num)
  have em2' : |val (w4 * ((c7 + w * c8) + w2 * c9)) -
      val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)| ≤ 1 / 2 ^ 79 := by
    have h1 := weaken_η em2; have h2 := pm hw4a ht79a; have h3 := pm ew4' ht79a; have h4 := pm hw4ex et79'
    have eq1 : val (w4 * ((c7 + w * c8) + w2 * c9)) -
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9) =
        (val (w4 * ((c7 + w * c8) + w2 * c9)) - val w4 * val ((c7 + w * c8) + w2 * c9)) +
        (val w4 - val w ^ 4) * val ((c7 + w * c8) + w2 * c9) +
        val w ^ 4 * (val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9)) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w4 * ((c7 + w * c8) + w2 * c9)) - val w4 * val ((c7 + w * c8) + w2 * c9)) +
        (val w4 - val w ^ 4) * val ((c7 + w * c8) + w2 * c9))
        (val w ^ 4 * (val ((c7 + w * c8) + w2 * c9) - (val c7 + val w * val c8 + val w ^ 2 * val c9)))
    have ht2 := abs_add_le (val (w4 * ((c7 + w * c8) + w2 * c9)) - val w4 * val ((c7 + w * c8) + w2 * c9))
        ((val w4 - val w ^ 4) * val ((c7 + w * c8) + w2 * c9))
    linarith only [ht1, ht2, h1, h2, h3, h4, h1u]
  have hm2a : |val (w4 * ((c7 + w * c8) + w2 * c9))| ≤ 1 / 7000000000 := by
    have := abs_le_of_sub em2'
    have h1 := abs_add_le (val c7 + val w * val c8) (val w ^ 2 * val c9)
    have h2 := pm hw2ex b9
    have h3 := pm hw4ex (show |val c7 + val w * val c8 + val w ^ 2 * val c9| ≤ 52 / 100 by linarith only [h1, at78, h2])
    linarith only [this, h3]
  -- s1 = m1 + m2
  obtain ⟨fs1, es1, -⟩ := rn_add fm1 fm2 hm1a hm2a (by norm_num)
  have es1' : |val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
      (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))| ≤ 1 / 2 ^ 65 := by
    have h1 := weaken_η es1
    have h2 := abs_add_le (val (w2 * (c5 + w * c6))) (val (w4 * ((c7 + w * c8) + w2 * c9)))
    have eq1 : val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
        (val w ^ 2 * (val c5 + val w * val c6) +
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)) =
        (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val (w2 * (c5 + w * c6)) + val (w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6)) +
        (val (w4 * ((c7 + w * c8) + w2 * c9)) -
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val (w2 * (c5 + w * c6)) + val (w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6)))
        (val (w4 * ((c7 + w * c8) + w2 * c9)) -
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))
    have ht2 := abs_add_le (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val (w2 * (c5 + w * c6)) + val (w4 * ((c7 + w * c8) + w2 * c9))))
        (val (w2 * (c5 + w * c6)) - val w ^ 2 * (val c5 + val w * val c6))
    linarith only [ht1, ht2, h1, h2, hm1a, hm2a, em1', em2', h1u]
  have hs1a : |val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))| ≤ 1 / 100000 := by
    have h1 := abs_le_of_sub (weaken_η es1)
    have h2 := abs_add_le (val (w2 * (c5 + w * c6))) (val (w4 * ((c7 + w * c8) + w2 * c9)))
    linarith only [h1, h2, hm1a, hm2a, h1u]
  -- t4 = w * c4, s2 = t4 + s1
  obtain ⟨ft4, et4, -⟩ := rn_mul fw f4 hw b4 (by norm_num)
  have et4' : |val (w * c4) - val w * val c4| ≤ 1 / 2 ^ 61 := by
    have h1 := weaken_η et4; have h2 := pm hw b4; linarith only [h1, h2, h1u]
  have ht4a : |val (w * c4)| ≤ 1 / 500 := by
    have := abs_le_of_sub et4'; have h2 := pm hw b4; linarith only [this, h2]
  obtain ⟨fs2, es2, -⟩ := rn_add ft4 fs1 ht4a hs1a (by norm_num)
  have es2' : |val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
      (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))| ≤ 1 / 2 ^ 60 := by
    have h1 := weaken_η es2
    have h2 := abs_add_le (val (w * c4)) (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))
    have eq1 : val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
        (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))) =
        (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
          (val (w * c4) + val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w * c4) - val w * val c4) +
        (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val w ^ 2 * (val c5 + val w * val c6) +
            val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))) := by ring
    rw [eq1]
    have ht1 := abs_add_le ((val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
          (val (w * c4) + val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))) +
        (val (w * c4) - val w * val c4))
        (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)) -
          (val w ^ 2 * (val c5 + val w * val c6) +
            val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))
    have ht2 := abs_add_le (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
          (val (w * c4) + val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))))
        (val (w * c4) - val w * val c4)
    linarith only [ht1, ht2, h1, h2, ht4a, hs1a, et4', es1', h1u]
  have hs2a : |val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))| ≤ 1 / 490 := by
    have h1 := abs_le_of_sub (weaken_η es2)
    have h2 := abs_add_le (val (w * c4)) (val (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9)))
    linarith only [h1, h2, ht4a, hs1a, h1u]
  -- q = c3 + s2
  obtain ⟨fq, eq_, -⟩ := rn_add f3 fs2 b3 hs2a (by norm_num)
  refine ⟨fq, ?_⟩
  have h1 := weaken_η eq_
  have h2 := abs_add_le (val c3) (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))))
  have hhorn : hornR [val c3, val c4, val c5, val c6, val c7, val c8, val c9] (val w) =
      val c3 + (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9))) := by
    simp only [hornR]; ring
  rw [hhorn]
  have eq1 : val q - (val c3 + (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
        val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))) =
      (val q - (val c3 + val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))))) +
      (val (w * c4 + (w2 * (c5 + w * c6) + w4 * ((c7 + w * c8) + w2 * c9))) -
        (val w * val c4 + (val w ^ 2 * (val c5 + val w * val c6) +
          val w ^ 4 * (val c7 + val w * val c8 + val w ^ 2 * val c9)))) := by ring
  rw [eq1]; refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, b3, hs2a, es2', h1u]

/-! ## `lo` and `tl` -/

set_option maxRecDepth 8000 in
/-- The low part `lo` of `P1`, on named steps. -/
private theorem l64Lo {wh zl q p1e ul c1l c2l c2h zz g m1 b a1 a2 a3 a4 a5 a6 lo : Binary64}
    (fwh : Fin64 wh) (fzl : Fin64 zl) (fq : Fin64 q) (fp1e : Fin64 p1e) (ful : Fin64 ul)
    (f1l : Fin64 c1l) (f2l : Fin64 c2l) (f2h : Fin64 c2h) (hwp1 : |val wh| ≤ 1)
    (hzl : |val zl| ≤ 1 / 2 ^ 52) (hqb : |val q| ≤ 1) (hp1eb : |val p1e| ≤ 1) (hulb : |val ul| ≤ 1)
    (b1l : |val c1l| ≤ 1 / 2 ^ 54) (b2l : |val c2l| ≤ 1 / 2 ^ 54) (b2h : |val c2h| ≤ 3 / 4)
    (dzz : zl + zl = zz) (dg : wh + zz = g) (dm1 : wh * g = m1) (db : m1 * q = b)
    (da1 : p1e + ul = a1) (da2 : a1 + c1l = a2) (da3 : c2l * wh = a3) (da4 : c2h * zl = a4)
    (da5 : a3 + a4 = a5) (da6 : a2 + a5 = a6) (dlo : a6 + b = lo) :
    Fin64 lo ∧ |val lo| ≤ 2 ^ 20 ∧ RE (val g) (val wh + (val zl + val zl)) ∧
      RE (val m1) (val wh * val g) ∧ RE (val b) (val m1 * val q) ∧ RE (val a1) (val p1e + val ul) ∧
      RE (val a2) (val a1 + val c1l) ∧ RE (val a3) (val c2l * val wh) ∧
      RE (val a4) (val c2h * val zl) ∧ RE (val a5) (val a3 + val a4) ∧
      RE (val a6) (val a2 + val a5) ∧ RE (val lo) (val a6 + val b) := by
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  have fzz : Fin64 (zl + zl) := add_fin fzl fzl
    ((abs_add_le _ _).trans (by linarith [show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have vzz : val (zl + zl) = val zl + val zl := by
    refine add_exact fzz ?_
    obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fzl
    refine ⟨m, e + 1, ?_, hm1, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; ring
  rw [dzz] at fzz vzz
  have hzzb : |val zz| ≤ 1 := by
    rw [vzz]; have := abs_add_le (val zl) (val zl); linarith only [this, hzl]
  obtain ⟨fg, -, ag⟩ := rn_add fwh fzz hwp1 hzzb (by norm_num)
  have eg := re_of (add_val fg)
  rw [vzz] at eg
  rw [dg] at fg ag eg
  obtain ⟨fm1, -, am1⟩ := rn_mul fwh fg hwp1 ag (by norm_num)
  have em1 := re_of (mul_val fm1)
  rw [dm1] at fm1 am1 em1
  obtain ⟨fb, -, ab⟩ := rn_mul fm1 fq am1 hqb (by norm_num)
  have eb := re_of (mul_val fb)
  rw [db] at fb ab eb
  obtain ⟨fa1, -, aa1⟩ := rn_add fp1e ful hp1eb hulb (by norm_num)
  have ea1 := re_of (add_val fa1)
  rw [da1] at fa1 aa1 ea1
  obtain ⟨fa2, -, aa2⟩ := rn_add fa1 f1l aa1 (b1l.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1))
    (by norm_num)
  have ea2 := re_of (add_val fa2)
  rw [da2] at fa2 aa2 ea2
  obtain ⟨fa3, -, aa3⟩ := rn_mul f2l fwh (b2l.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1))
    hwp1 (by norm_num)
  have ea3 := re_of (mul_val fa3)
  rw [da3] at fa3 aa3 ea3
  obtain ⟨fa4, -, aa4⟩ := rn_mul f2h fzl (b2h.trans (by norm_num : (3 : ℝ) / 4 ≤ 1))
    hzl1 (by norm_num)
  have ea4 := re_of (mul_val fa4)
  rw [da4] at fa4 aa4 ea4
  obtain ⟨fa5, -, aa5⟩ := rn_add fa3 fa4 aa3 aa4 (by norm_num)
  have ea5 := re_of (add_val fa5)
  rw [da5] at fa5 aa5 ea5
  obtain ⟨fa6, -, aa6⟩ := rn_add fa2 fa5 aa2 aa5 (by norm_num)
  have ea6 := re_of (add_val fa6)
  rw [da6] at fa6 aa6 ea6
  obtain ⟨flo, -, alo⟩ := rn_add fa6 fb aa6 ab (by norm_num)
  have elo := re_of (add_val flo)
  rw [dlo] at flo alo elo
  exact ⟨flo, alo.trans (by norm_num), eg, em1, eb, ea1, ea2, ea3, ea4, ea5, ea6, elo⟩

set_option maxRecDepth 8000 in
/-- The low part `tl` of `w·P1`, on named steps. -/
private theorem l64Tl {wh zl lo p1h t1 g2 m2 m3 s3 tl : Binary64} (fwh : Fin64 wh) (fzl : Fin64 zl)
    (flo : Fin64 lo) (fp1h : Fin64 p1h) (ft1 : Fin64 t1) (hwp1 : |val wh| ≤ 1)
    (hzl : |val zl| ≤ 1 / 2 ^ 52) (alo : |val lo| ≤ 2 ^ 20) (hp1b : |val p1h| ≤ 1447 / 1000)
    (ht1b : |val t1| ≤ 1) (dg2 : wh + zl = g2) (dm2 : g2 * lo = m2) (dm3 : zl * p1h = m3)
    (ds3 : m2 + m3 = s3) (dtl : t1 + s3 = tl) :
    Fin64 tl ∧ |val tl| ≤ 2 ^ 30 ∧ val g2 = Model.roundAt fmt (val wh + val zl) ∧
      val m2 = Model.roundAt fmt (val g2 * val lo) ∧ val m3 = Model.roundAt fmt (val zl * val p1h) ∧
      val s3 = Model.roundAt fmt (val m2 + val m3) ∧ val tl = Model.roundAt fmt (val t1 + val s3) := by
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  obtain ⟨fg2, -, ag2⟩ := rn_add fwh fzl hwp1 hzl1 (by norm_num)
  have vg2 := add_val fg2
  rw [dg2] at fg2 ag2 vg2
  obtain ⟨fm2, -, am2⟩ := rn_mul fg2 flo ag2 alo (by norm_num)
  have vm2 := mul_val fm2
  rw [dm2] at fm2 am2 vm2
  obtain ⟨fm3, -, am3⟩ := rn_mul fzl fp1h hzl1 (hp1b.trans (by norm_num : (1447 : ℝ) / 1000 ≤ 3 / 2))
    (by norm_num)
  have vm3 := mul_val fm3
  rw [dm3] at fm3 am3 vm3
  obtain ⟨fs3, -, as3⟩ := rn_add fm2 fm3 am2 am3 (by norm_num)
  have vs3 := add_val fs3
  rw [ds3] at fs3 as3 vs3
  obtain ⟨ftl, -, atl⟩ := rn_add ft1 fs3 ht1b as3 (by norm_num)
  have vtl := add_val ftl
  rw [dtl] at ftl atl vtl
  exact ⟨ftl, atl.trans (by norm_num), vg2, vm2, vm3, vs3, vtl⟩

/-! ## The middle -/

set_option maxRecDepth 8000 in
/-- **The middle without FMA keeps `L64MidOK`.** -/
theorem l64Mid0_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) :
    L64MidOK l64Mid0 W c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 := by
  intro wh zl p1h p1e ul t1 fwh fzl fp1h fp1e ful ft1 hwhb hzl hp1b hp1eb hulb ht1b
  obtain ⟨hc1h0, hc1h, hc1l, hc2h0, hc2h, hc2l, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, d1l⟩, d2h⟩, d2l⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩ := hdec
  obtain ⟨f1l, v1l⟩ := of_decodes d1l
  obtain ⟨f2h, v2h⟩ := of_decodes d2h
  obtain ⟨f2l, v2l⟩ := of_decodes d2l
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨f7, v7⟩ := of_decodes d7
  obtain ⟨f8, v8⟩ := of_decodes d8
  obtain ⟨f9, v9⟩ := of_decodes d9
  have r1l := cast_abs_le' hc1l
  have r2h := cast_abs_le' hc2h
  have r2l := cast_abs_le' hc2l
  have r3 := cast_abs_le' hc3
  have r4 := cast_abs_le' hc4
  have r5 := cast_abs_le' hc5
  have r6 := cast_abs_le' hc6
  have r7 := cast_abs_le' hc7
  have r8 := cast_abs_le' hc8
  have r9 := cast_abs_le' hc9
  push_cast at r1l r2l r3 r4 r5 r6 r7 r8 r9 r2h
  have b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54 := by rw [v1l]; exact r1l
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have b2l : |val (d64 W.wC2l)| ≤ 1 / 2 ^ 54 := by rw [v2l]; exact r2l
  have hCs : ∀ c ∈ [(c3 : ℝ), c4, c5, c6, c7, c8, c9], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h <;> rw [h]
    exacts [r3, r4, r5, r6, r7, r8, r9]
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  have hzl1 : |val zl| ≤ 1 := hzl.trans (by norm_num)
  obtain ⟨fq, eq⟩ := l64_horner fwh hwhb f3 f4 f5 f6 f7 f8 f9 (by rw [v3]; exact r3)
    (by rw [v4]; exact r4) (by rw [v5]; exact r5) (by rw [v6]; exact r6) (by rw [v7]; exact r7)
    (by rw [v8]; exact r8) (by rw [v9]; exact r9)
  change Fin64 (l64Q W wh) at fq
  change |val (l64Q W wh) - _| ≤ _ at eq
  rw [v3, v4, v5, v6, v7, v8, v9] at eq
  have hqb : |val (l64Q W wh)| ≤ 1 := by
    have h1 := hornR_le (hwhb.trans (by norm_num)) _ hCs
    have h2 := abs_le_of_sub eq; linarith only [h1, h2]
  obtain ⟨flo, alo, eg, em1, eb, ea1, ea2, ea3, ea4, ea5, ea6, elo⟩ := l64Lo fwh fzl fq fp1e ful f1l
    f2l f2h hwp1 hzl hqb hp1eb hulb b1l b2l b2h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨ftl, atl, vg2, vm2, vm3, vs3, vtl⟩ := l64Tl fwh fzl flo fp1h ft1 hwp1 hzl alo hp1b ht1b
    rfl rfl rfl rfl rfl
  rw [v1l] at ea2
  rw [v2l] at ea3
  rw [v2h] at ea4
  refine ⟨ftl, atl, fun h0 z0 t0 => ?_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq, eg, em1, eb,
    ea1, ea2, ea3, ea4, ea5, ea6, elo, re_of vg2, re_of vm2, re_of vm3, re_of vs3, re_of vtl⟩
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have vg20 : val (wh + zl) = 0 := by rw [vg2, h0, z0, add_zero, g0]
  refine vtl.trans ?_
  rw [t0, vs3, vm2, vm3, vg20, z0]
  simp only [zero_mul, add_zero, g0]

end Mathri.Log2
