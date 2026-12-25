/-
The reduction of the binary64 programs on `x·S(x²)` without FMA (`Mathri.Atan.Geo.fnN`): the row read is that
of a cell of `x²` (`red_specN`), and the reduced argument `t` near `T = x² - w`:

* `t_split8`, `t_split`: from the halves of `x`, `t = (xh·xh - w) + xl·(x + xh)`, within
  `2.1·2^-53·|T| + 2^-74·x²`, for `p0` and `cr`, and the two exact or nearly exact halves of `x·c_0`;
* `t_plain`: `t = x·x - w`, within `2^-53·(x² + 1.1·|T|)`, for the lower tiers.
-/
module

public import Mathri.Atan.F64.NoFma.GeoFn
public import Mathri.Atan.F64.Geo.Red
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem w_one : Fin64 (SL.word 0x3ff0000000000000) ∧ val (SL.word 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [show SL.word _ = _ from rfl, this.2]; norm_num⟩

private theorem w_pred : Fin64 (SL.word 0x3fefffffffffffff) ∧
    val (SL.word 0x3fefffffffffffff) = 1 - 1 / 2 ^ 53 := by
  have := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  exact ⟨this.1, by rw [show SL.word _ = _ from rfl, this.2]; norm_num⟩

private theorem big17 : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `x·x`, rounded. -/
private theorem sq_near {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ 65536) :
    Fin64 (x * x) ∧ |val (x * x) - val x ^ 2| ≤ 1 / 9007199254740992 * val x ^ 2 + 1 / 2 ^ 200 ∧
      0 ≤ val (x * x) := by
  have e : val x * val x = val x ^ 2 := by ring
  have f : Fin64 (x * x) := mul_fin fx fx (by
    rw [e, abs_of_nonneg (sq_nonneg _)]; linarith only [hx, big17])
  refine ⟨f, ?_, ?_⟩
  · have := rnd200 (val x * val x)
    rwa [← mul_val f, e, abs_of_nonneg (sq_nonneg (val x))] at this
  · rw [mul_val f, e]
    have := Model.roundAt_mono fmt (sq_nonneg (val x))
    rwa [roundAt_of_onGrid onGrid_zero] at this

/-- **The reduction**: the row read is that of a cell of `x²`. -/
theorem red_specN {A : Anch} (hA : Std A) {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax A.asn) :
    ∃ p < A.N, A.In p (val x ^ 2) ∧ (rowJ A.asn (uN A.asn x)).toNat = rowOf A.asn p := by
  have hsq := sq_nonneg (val x)
  have hx6 : val x ^ 2 ≤ 65536 := hx.trans (by unfold xMax; split_ifs <;> norm_num)
  obtain ⟨fm, em, m0⟩ := sq_near fx hx6
  obtain ⟨m1, m2⟩ := abs_le.1 em
  cases has : A.asn with
  | false =>
    rw [has] at hx
    simp only [xMax, Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨f1, v1⟩ := w_one
    have fu : Fin64 (uN false x) := by
      simp only [uN, Bool.false_eq_true, ↓reduceIte]
      exact add_fin f1 fm (by rw [v1, abs_of_nonneg (by linarith only [m0])]; linarith only [m2, hx, big17])
    have vu : val (uN false x) = Model.roundAt fmt (1 + val (x * x)) := by
      rw [← v1]; exact add_val fu
    have eu := rnd200 (1 + val (x * x))
    have hy1 : 1 ≤ val (uN false x) := by
      rw [vu]
      have := Model.roundAt_mono fmt (show (1 : ℝ) ≤ 1 + val (x * x) by linarith only [m0])
      rwa [roundAt_of_onGrid (v1 ▸ onGrid_val f1 : OnGrid 1)] at this
    rw [← vu, abs_of_nonneg (by linarith only [m0] : 0 ≤ 1 + val (x * x))] at eu
    obtain ⟨e1, e2⟩ := abs_le.1 eu
    have k := cell_atan hA has hx fu hy1 (by linarith only [e1, m1, m2, hsq]) (by linarith only [e2, m1, m2, hsq])
    rwa [has] at k
  | true =>
    rw [has] at hx
    simp only [xMax, ↓reduceIte] at hx
    obtain ⟨f1, v1⟩ := w_pred
    have h0 : 0 ≤ 1 - 1 / 2 ^ 53 - val (x * x) := by linarith only [m2, hx, hsq]
    have fu : Fin64 (uN true x) := by
      simp only [uN, ↓reduceIte]
      exact sub_fin f1 fm (by rw [v1, abs_of_nonneg h0]; linarith only [m0, big17])
    have vu : val (uN true x) = Model.roundAt fmt (1 - 1 / 2 ^ 53 - val (x * x)) := by
      rw [← v1]; exact sub_val fu
    have eu := rnd200 (1 - 1 / 2 ^ 53 - val (x * x))
    have hy1 : val (uN true x) < 1 := by
      rw [vu]
      have := Model.roundAt_mono fmt (show 1 - 1 / 2 ^ 53 - val (x * x) ≤ 1 - 1 / 2 ^ 53 by linarith only [m0])
      rw [roundAt_of_onGrid (v1 ▸ onGrid_val f1 : OnGrid (1 - 1 / 2 ^ 53))] at this
      exact this.trans_lt (by norm_num)
    rw [← vu, abs_of_nonneg h0] at eu
    obtain ⟨e1, e2⟩ := abs_le.1 eu
    have k := cell_asin hA has hx fu hy1 (by linarith only [e1, m1, m2, hsq, hx, m0])
      (by linarith only [e2, m1, m2, hsq, hx, m0])
    rwa [has] at k

/-- **The reduced argument**, from `x·x`. -/
theorem t_plain {x w : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ 65536) (fw : Fin64 w) (hw : |val w| ≤ 65536) :
    Fin64 (x * x - w) ∧ |val (x * x - w) - (val x ^ 2 - val w)| ≤
      1 / 9007199254740992 * (val x ^ 2 + 11 / 10 * |val x ^ 2 - val w|) + 1 / 2 ^ 80 := by
  obtain ⟨fm, em, m0⟩ := sq_near fx hx
  have hsq := sq_nonneg (val x)
  have k := abs_add_le (val (x * x) - val x ^ 2) (val x ^ 2 - val w)
  rw [sub_add_sub_cancel] at k
  have k2 := abs_sub (val x ^ 2) (val w)
  rw [abs_of_nonneg hsq] at k2
  have f : Fin64 (x * x - w) := sub_fin fm fw (by linarith only [k, k2, em, hx, hw, big17])
  refine ⟨f, ?_⟩
  have e := rnd200 (val (x * x) - val w)
  rw [← sub_val f] at e
  have t := abs_add_le (val (x * x - w) - (val (x * x) - val w)) (val (x * x) - val x ^ 2)
  rw [show val (x * x - w) - (val (x * x) - val w) + (val (x * x) - val x ^ 2) =
    val (x * x - w) - (val x ^ 2 - val w) by ring] at t
  linarith only [t, e, em, k, hx, hsq, abs_nonneg (val x ^ 2 - val w)]

/-- **The reduced argument**, from the halves of `x`, and the halves of `x·c`, for a `c` of 26 bits. -/
theorem t_split8 {x w c : Binary64} (fx : Fin64 x) (hx1 : |val x| ≤ 2 ^ 8) (hx0 : 1 / 2 ^ 60 ≤ |val x|)
    (fw : Fin64 w) (hw : |val w| ≤ 65536) (fc : Fin64 c) (hc : hi c 27 = c) (hc0 : 1 / 2 ^ 8 ≤ val c)
    (hc1 : val c ≤ 2) :
    let xh := hi x 27
    let t := (xh * xh - w) + (x - xh) * (x + xh)
    (Fin64 t ∧ |val t - (val x ^ 2 - val w)| ≤
      21 / 10 / 9007199254740992 * |val x ^ 2 - val w| + 1 / 2 ^ 74 * val x ^ 2) ∧
    (Fin64 (xh * c) ∧ |val (xh * c)| ≤ val c * |val x|) ∧
    (Fin64 ((x - xh) * c) ∧ |val x * val c - val (xh * c)| ≤ 1 / 2 ^ 25 * (val c * |val x|) ∧
      |val ((x - xh) * c) - (val x * val c - val (xh * c))| ≤ 1 / 2 ^ 77 * (val c * |val x|)) := by
  intro xh t
  have n1022 : ∀ {v : ℝ}, 1 / 2 ^ 60 ≤ |v| → (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h => by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans ?_
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact h
  have p500 : ∀ {v : ℝ}, 1 / 2 ^ 62 ≤ |v| → (2 : ℝ) ^ (-500 : ℤ) ≤ |v| := fun h => by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -62)).trans ?_
    rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]; exact h
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 20 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans big17
  have hca : |val c| = val c := abs_of_pos (by linarith only [hc0])
  obtain ⟨fh, ⟨M1, e1, hM1e, hM1, -⟩, gl, hl, hh⟩ := hi_spec fx (.inr (n1022 hx0)) 27 ⟨by norm_num, by norm_num⟩
  obtain ⟨-, ⟨M2, e2, hM2e, hM2, -⟩, -, -, -⟩ :=
    hi_spec fc (.inr (n1022 (by rw [hca]; linarith only [hc0]))) 27 ⟨by norm_num, by norm_num⟩
  rw [hc] at hM2e
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hl
  change Fin64 xh at fh
  change val xh = _ at hM1e
  change OnGrid (val x - val xh) at gl
  change |val x - val xh| ≤ _ at hl
  change |val xh| ≤ _ at hh
  have ha := abs_nonneg (val x)
  have hh0 : 1 / 2 ^ 62 ≤ |val xh| := by
    have := abs_add_le (val xh) (val x - val xh)
    rw [add_sub_cancel] at this
    linarith only [this, hl, hx0]
  have M27 : ∀ {M : ℤ}, |M| < 2 ^ (53 - 27) → |M| < 2 ^ 27 := fun h => h.trans (by norm_num)
  -- the products
  have hsq : val x ^ 2 = |val x| * |val x| := by rw [← sq_abs]; ring
  have hsq1 : |val x| * |val x| ≤ 2 ^ 8 * |val x| := mul_le_mul_of_nonneg_right hx1 ha
  have hsq0 : 1 / 2 ^ 60 * (1 / 2 ^ 60) ≤ |val x| * |val x| := mul_le_mul hx0 hx0 (by norm_num) ha
  have bhh : |val xh * val xh| ≤ |val x| * |val x| := by rw [abs_mul]; exact mul_le_mul hh hh (abs_nonneg _) ha
  have fhh : Fin64 (xh * xh) := mul_fin fh fh (big (by linarith only [bhh, hsq1, hx1]))
  have vhh : val (xh * xh) = val xh * val xh :=
    mul_exact fhh (onGrid_mul_split hM1e hM1e (M27 hM1) (by simpa using hM1) (p500 hh0) (p500 hh0))
  have bhc : |val xh * val c| ≤ val c * |val x| := by
    rw [abs_mul, hca, mul_comm]; exact mul_le_mul_of_nonneg_left hh (by linarith only [hc0])
  have hcx : val c * |val x| ≤ 2 * 2 ^ 8 := mul_le_mul hc1 hx1 ha (by norm_num)
  have fhc : Fin64 (xh * c) := mul_fin fh fc (big (by linarith only [bhc, hcx]))
  have vhc : val (xh * c) = val xh * val c :=
    mul_exact fhc (onGrid_mul_split hM1e hM2e (M27 hM1) (by simpa using hM2) (p500 hh0)
      (p500 (by rw [hca]; linarith only [hc0])))
  -- the low half
  have fl : Fin64 (x - xh) := sub_fin fx fh (big (by linarith only [hl, hx1]))
  have vl : val (x - xh) = val x - val xh := sub_exact fl gl
  have hcx0 : 1 / 2 ^ 8 * (1 / 2 ^ 60) ≤ val c * |val x| :=
    mul_le_mul hc0 hx0 (by norm_num) (by linarith only [hc0])
  have blc : |val (x - xh) * val c| ≤ 1 / 2 ^ 25 * (val c * |val x|) := by
    rw [vl, abs_mul, hca]
    have := mul_le_mul_of_nonneg_right hl (by linarith only [hc0] : 0 ≤ val c)
    linarith only [this]
  have flc : Fin64 ((x - xh) * c) := mul_fin fl fc (big (by linarith only [blc, hcx]))
  have elc := rnd200 (val (x - xh) * val c)
  rw [← mul_val flc] at elc
  have hid : val x * val c - val (xh * c) = val (x - xh) * val c := by rw [vhc, vl]; ring
  refine ⟨?_, ⟨fhc, by rw [vhc]; exact bhc⟩, ⟨flc, by rw [hid]; exact blc, ?_⟩⟩
  swap
  · rw [hid]; linarith only [elc, blc, hcx0]
  -- `t`
  have bw := abs_sub (val (xh * xh)) (val w)
  rw [vhh] at bw
  have fb : Fin64 (xh * xh - w) := sub_fin fhh fw (big (by rw [vhh]; linarith only [bw, bhh, hsq1, hx1, hw]))
  have eb := rnd200 (val (xh * xh) - val w)
  rw [← sub_val fb, vhh] at eb
  have bs := abs_add_le (val x) (val xh)
  have fs : Fin64 (x + xh) := add_fin fx fh (big (by linarith only [bs, hh, hx1]))
  have es := rnd200 (val x + val xh)
  rw [← add_val fs] at es
  have bs2 : |val (x + xh)| ≤ 3 * |val x| := by
    have := abs_le_of_sub es; linarith only [this, bs, hh, hx0]
  have bp : |val (x - xh) * val (x + xh)| ≤ 1 / 2 ^ 25 * |val x| * (3 * |val x|) :=
    pm (by rw [vl]; exact hl) bs2
  have fp : Fin64 ((x - xh) * (x + xh)) := mul_fin fl fs (big (by linarith only [bp, hsq1, hx1]))
  have ep := rnd200 (val (x - xh) * val (x + xh))
  rw [← mul_val fp] at ep
  have ep2 : |val (x - xh) * (val (x + xh) - (val x + val xh))| ≤
      1 / 2 ^ 25 * |val x| * (3 / 9007199254740992 * |val x| + 1 / 2 ^ 200) :=
    pm (by rw [vl]; exact hl) (es.trans (by linarith only [bs, hh, ha]))
  have ec : |val ((x - xh) * (x + xh)) - (val x ^ 2 - val xh * val xh)| ≤ 1 / 2 ^ 75 * (|val x| * |val x|) := by
    have e : val ((x - xh) * (x + xh)) - (val x ^ 2 - val xh * val xh) =
        (val ((x - xh) * (x + xh)) - val (x - xh) * val (x + xh)) +
          val (x - xh) * (val (x + xh) - (val x + val xh)) := by rw [vl]; ring
    rw [e]
    have := abs_add_le (val ((x - xh) * (x + xh)) - val (x - xh) * val (x + xh))
      (val (x - xh) * (val (x + xh) - (val x + val xh)))
    linarith only [this, ep, ep2, bp, hsq0, hx0, hsq1, hx1, ha]
  have hT0 := abs_nonneg (val x ^ 2 - val w)
  have bhw : |val xh * val xh - val w| ≤ |val x ^ 2 - val w| + 1 / 2 ^ 23 * (|val x| * |val x|) := by
    have k := abs_sub (val x ^ 2 - val w) (val x ^ 2 - val xh * val xh)
    rw [show val x ^ 2 - val w - (val x ^ 2 - val xh * val xh) = val xh * val xh - val w by ring] at k
    have k2 : |val x ^ 2 - val xh * val xh| ≤ 1 / 2 ^ 25 * |val x| * (2 * |val x|) := by
      rw [show val x ^ 2 - val xh * val xh = (val x - val xh) * (val x + val xh) by ring]
      exact pm hl (by linarith only [bs, hh])
    linarith only [k, k2, hsq0]
  have es2 : |val (xh * xh - w) + val ((x - xh) * (x + xh)) - (val x ^ 2 - val w)| ≤
      1 / 9007199254740992 * |val x ^ 2 - val w| + (1 / 2 ^ 75 + 1 / 2 ^ 76) * (|val x| * |val x|) +
        1 / 2 ^ 200 := by
    have k := abs_add_le (val (xh * xh - w) - (val xh * val xh - val w))
      (val ((x - xh) * (x + xh)) - (val x ^ 2 - val xh * val xh))
    rw [show val (xh * xh - w) - (val xh * val xh - val w) +
      (val ((x - xh) * (x + xh)) - (val x ^ 2 - val xh * val xh)) =
        val (xh * xh - w) + val ((x - xh) * (x + xh)) - (val x ^ 2 - val w) by ring] at k
    linarith only [k, eb, ec, bhw]
  have bT : |val x ^ 2 - val w| ≤ 131072 := by
    have := abs_sub (val x ^ 2) (val w)
    rw [abs_of_nonneg (sq_nonneg (val x)), hsq] at this
    rw [hsq]; linarith only [this, hsq1, hx1, hw]
  have bt := abs_le_of_sub es2
  have ft : Fin64 t := add_fin fb fp (big (by linarith only [bt, bT, hsq1, hx1]))
  have et := rnd200 (val (xh * xh - w) + val ((x - xh) * (x + xh)))
  rw [← add_val ft] at et
  refine ⟨ft, ?_⟩
  have k := abs_add_le (val t - (val (xh * xh - w) + val ((x - xh) * (x + xh))))
    (val (xh * xh - w) + val ((x - xh) * (x + xh)) - (val x ^ 2 - val w))
  rw [sub_add_sub_cancel] at k
  change |val t - _| ≤ _ at et
  rw [hsq] at *
  linarith only [k, et, es2, bt, hT0, hsq0]

/-- The same for `|x| ≤ 1`, the error of `t` absolute. -/
theorem t_split {x w c : Binary64} (fx : Fin64 x) (hx1 : |val x| ≤ 1) (hx0 : 1 / 2 ^ 60 ≤ |val x|)
    (fw : Fin64 w) (hw : |val w| ≤ 65536) (fc : Fin64 c) (hc : hi c 27 = c) (hc0 : 1 / 2 ≤ val c)
    (hc1 : val c ≤ 2) :
    let xh := hi x 27
    let t := (xh * xh - w) + (x - xh) * (x + xh)
    (Fin64 t ∧ |val t - (val x ^ 2 - val w)| ≤
      21 / 10 / 9007199254740992 * |val x ^ 2 - val w| + 1 / 2 ^ 74) ∧
    (Fin64 (xh * c) ∧ |val (xh * c)| ≤ val c * |val x|) ∧
    (Fin64 ((x - xh) * c) ∧ |val x * val c - val (xh * c)| ≤ 1 / 2 ^ 25 * (val c * |val x|) ∧
      |val ((x - xh) * c) - (val x * val c - val (xh * c))| ≤ 1 / 2 ^ 77 * (val c * |val x|)) := by
  obtain ⟨⟨ft, et⟩, h2, h3⟩ := t_split8 fx (hx1.trans (by norm_num)) hx0 fw hw fc hc
    (le_trans (by norm_num) hc0) hc1
  refine ⟨⟨ft, et.trans ?_⟩, h2, h3⟩
  have : val x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx1
  linarith only [this]

end Mathri.Atan.Geo
