/-
`1 - a²` as a double-double for `a ≤ 3/4`, without FMA (`a64WLo`, the binary64 `asin_p0` and
`acos_p0` below `1/√2`):

    (p, e) = prod(a, a),  v = 1 - p,  vt = (1 - v) - p,  w0 = vt - e,  (wh, wl) = Fast2Sum(v, w0)

`vt = 1 - p - v` exactly: for `p ≥ 1/2`, `v = 1 - p` (Sterbenz) and `vt = 0`; otherwise
`v ≥ 1/2`, `1 - v` is exact (Sterbenz) and `vt` is the rounding error of `1 - p`. Then
`wh + wl = v + w0` is `1 - a²` within about `2^-72` (stated `2^-67` relative).
-/
module

public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000 in
/-- `v = RN(1 - p)` and `vt = (1 - v) - p = 1 - p - v`, exactly, for `0 ≤ p ≤ 1`. -/
private theorem wlo_v {p : Binary64} (fp : Fin64 p) (hp0 : 0 ≤ val p) (hp1 : val p ≤ 1) :
    Fin64 (d64 wOne64 - p) ∧ Fin64 (d64 wOne64 - (d64 wOne64 - p) - p) ∧
    val (d64 wOne64 - p) = Model.roundAt fmt (1 - val p) ∧
    val (d64 wOne64 - (d64 wOne64 - p) - p) = 1 - val p - val (d64 wOne64 - p) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fv, vv⟩ := sub_ok f1 fp (by
    rw [v1, abs_of_nonneg (by linarith only [hp1])]; linarith only [hp0])
  rw [v1] at vv
  refine ⟨fv, ?_⟩
  rcases le_or_gt (1 / 2) (val p) with h | h
  · obtain ⟨-, ex⟩ := sub_sterb f1 fp (by rw [v1]; linarith only [h]) (by rw [v1]; linarith only [hp1])
      (by rw [v1]; norm_num)
    rw [v1] at ex
    obtain ⟨f2, v2⟩ := sub_ex f1 fv (by rw [v1, ex, sub_sub_cancel]; exact onGrid_val fp) (by
      rw [v1, ex, sub_sub_cancel, abs_of_nonneg hp0]; linarith only [hp1])
    rw [v1, ex, sub_sub_cancel] at v2
    obtain ⟨f3, v3⟩ := sub_ex f2 fp (by rw [v2, sub_self]; exact onGrid_zero) (by
      rw [v2, sub_self, abs_zero]; norm_num)
    refine ⟨f3, by rw [vv], ?_⟩
    rw [v3, v2, ex]; ring
  · have hv1 : 1 / 2 ≤ val (d64 wOne64 - p) := by
      rw [vv]
      have := rn_ge (onGrid_pow 1 (by norm_num)) (show 1 / 2 ^ 1 ≤ 1 - val p by linarith only [h])
      norm_num at this ⊢; exact this
    have hv2 : val (d64 wOne64 - p) ≤ 1 := by
      rw [vv]; exact rn_le onGrid_one (by linarith only [hp0])
    obtain ⟨f2, v2⟩ := sub_sterb f1 fv (by rw [v1]; linarith only [hv1]) (by rw [v1]; linarith only [hv2])
      (by rw [v1]; norm_num)
    rw [v1] at v2
    have hg : OnGrid (val (d64 wOne64 - (d64 wOne64 - p)) - val p) := by
      rw [v2, vv]
      have := add_err_onGrid onGrid_one (onGrid_neg (onGrid_val fp))
      rw [← sub_eq_add_neg] at this
      convert this using 1; ring
    obtain ⟨f3, v3⟩ := sub_ex f2 fp hg (by
      rw [v2]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hv1, hv2, hp0, hp1])
    refine ⟨f3, vv, ?_⟩
    rw [v3, v2]; ring

set_option maxRecDepth 4000 in
/-- `a64WLo` on `(p, e) = prod(a, a)` and `v`, `vt` as given by `wlo_v`. -/
private theorem wlo_core {a p e v vt : Binary64} (ha0 : 1 / 2 ^ 56 ≤ val a) (ha1 : val a ≤ 3 / 4)
    (fe : Fin64 e) (fv : Fin64 v) (fvt : Fin64 vt)
    (hP : |val a * val a - val p| ≤ 1 / 2 ^ 23 * (val a * val a))
    (hE : |val e - (val a * val a - val p)| ≤ 1 / 2 ^ 73 * (val a * val a) + 1 / 2 ^ 190)
    (vv : val v = Model.roundAt fmt (1 - val p)) (vvt : val vt = 1 - val p - val v) :
    Fin64 (a64F2S v (vt - e)).1 ∧ Fin64 (a64F2S v (vt - e)).2 ∧ 1 / 4 ≤ val (a64F2S v (vt - e)).1 ∧ val (a64F2S v (vt - e)).1 ≤ 1 ∧
    |val (a64F2S v (vt - e)).2| ≤ val (a64F2S v (vt - e)).1 / 2 ^ 52 ∧
    |val (a64F2S v (vt - e)).1 + val (a64F2S v (vt - e)).2 - (1 - val a ^ 2)| ≤ (1 - val a ^ 2) / 2 ^ 67 := by
  have hA : 0 < val a := by linarith only [ha0]
  have hAA0 : 1 / 2 ^ 112 ≤ val a * val a := by
    have := mul_le_mul ha0 ha0 (by norm_num) hA.le; norm_num at this ⊢; linarith only [this]
  have hAA1 : val a * val a ≤ 9 / 16 := by
    have := mul_le_mul ha1 ha1 hA.le (by norm_num); linarith only [this]
  have hP' := abs_le.1 hP
  have hE' := abs_le.1 hE
  have hV := rn_err (1 - val p)
  rw [← vv, abs_of_pos (show (0 : ℝ) < 1 - val p by linarith only [hP', hAA1])] at hV
  have hVn := round_nearest onGrid_one (1 - val p)
  rw [← vv, sub_sub_cancel, abs_of_nonneg (show (0 : ℝ) ≤ val p by linarith only [hP', hAA0])]
    at hVn
  have hV' := abs_le.1 hV
  have hVn' := abs_le.1 hVn
  obtain ⟨fw, vw⟩ := sub_ok fvt fe (by
    rw [vvt]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hV', hP', hE', hAA0, hAA1])
  have bW : |val vt - val e| ≤ 2 * (val a * val a) + 1 / 2 ^ 190 := by
    rw [vvt]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hVn', hP', hE', hAA0, hAA1]
  have bW2 : |val vt - val e| ≤ 1 / 2 ^ 21 := by
    rw [vvt]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hV', hP', hE', hAA0, hAA1]
  have bW' := abs_le.1 bW
  have bW2' := abs_le.1 bW2
  have hW := rn_err (val vt - val e)
  rw [← vw] at hW
  have hW' := abs_le.1 hW
  generalize vt - e = w at fw vw hW hW' ⊢
  obtain ⟨fwh, fwl, vwh, vsum⟩ := f2s_spec fv fw (by linarith only [hV', hP', hAA1])
    (by linarith only [hV', hP', hAA1]) (abs_le.2 ⟨by linarith only [hW', bW2, bW2', hV', hP', hAA1],
      by linarith only [hW', bW2, bW2', hV', hP', hAA1]⟩)
  generalize (a64F2S v w).1 = wh at fwh vwh vsum ⊢
  generalize (a64F2S v w).2 = wl at fwl vsum ⊢
  have hS0 : 1 / 4 ≤ val v + val w := by linarith only [hV', hW', bW2, bW2', hP', hAA1]
  have hS1 : val v + val w ≤ 1 := by linarith only [vvt, hW', bW, bW', hE', hAA0]
  have hR := rn_err (val v + val w)
  rw [← vwh, abs_of_pos (show (0 : ℝ) < val v + val w by linarith only [hS0])] at hR
  have hR' := abs_le.1 hR
  have hwl : val wl = val v + val w - val wh := by linarith only [vsum]
  refine ⟨fwh, fwl, ?_, ?_, ?_, ?_⟩
  · rw [vwh]
    have := rn_ge (onGrid_pow 2 (by norm_num)) (show 1 / 2 ^ 2 ≤ val v + val w by
      linarith only [hS0])
    norm_num at this ⊢; exact this
  · rw [vwh]; exact rn_le onGrid_one hS1
  · rw [hwl]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hR', hS0]
  · rw [vsum, sq]
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [vvt, hW', bW2, bW2', hE', hAA0, hAA1]

set_option maxRecDepth 4000 in
theorem a64WLo_spec67 {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 56 ≤ val a)
    (ha1 : val a ≤ 3 / 4) :
    Fin64 (a64WLo fm a).1 ∧ Fin64 (a64WLo fm a).2 ∧ 1 / 4 ≤ val (a64WLo fm a).1 ∧ val (a64WLo fm a).1 ≤ 1 ∧
    |val (a64WLo fm a).2| ≤ val (a64WLo fm a).1 / 2 ^ 52 ∧
    |val (a64WLo fm a).1 + val (a64WLo fm a).2 - (1 - val a ^ 2)| ≤ (1 - val a ^ 2) / 2 ^ 67 := by
  have hA : 0 < val a := by linarith only [ha0]
  obtain ⟨fp, fe, hP, hE⟩ := prodF_spec fm fa fa
    (by rw [abs_of_pos hA]; linarith only [ha0]) (by rw [abs_of_pos hA]; linarith only [ha1])
    (Or.inr (by rw [abs_of_pos hA]; linarith only [ha0])) (by rw [abs_of_pos hA]; linarith only [ha1])
  rw [abs_of_pos hA] at hP hE
  have hAA0 : 0 ≤ val a * val a := (mul_pos hA hA).le
  have hAA1 : val a * val a ≤ 9 / 16 := by
    have := mul_le_mul ha1 ha1 hA.le (by norm_num); linarith only [this]
  have hP' := abs_le.1 hP
  obtain ⟨fv, fvt, vv, vvt⟩ := wlo_v fp (by linarith only [hP', hAA0]) (by linarith only [hP', hAA1])
  exact wlo_core ha0 ha1 fe fv fvt hP hE vv vvt

/-- `a64WLo_spec67` with the bound `2^-65` of the `p0` programs. -/
theorem a64WLo_spec {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 56 ≤ val a)
    (ha1 : val a ≤ 3 / 4) :
    Fin64 (a64WLo fm a).1 ∧ Fin64 (a64WLo fm a).2 ∧ 1 / 4 ≤ val (a64WLo fm a).1 ∧ val (a64WLo fm a).1 ≤ 1 ∧
    |val (a64WLo fm a).2| ≤ val (a64WLo fm a).1 / 2 ^ 52 ∧
    |val (a64WLo fm a).1 + val (a64WLo fm a).2 - (1 - val a ^ 2)| ≤ (1 - val a ^ 2) / 2 ^ 65 := by
  obtain ⟨h1, h2, h3, h4, h5, he⟩ := a64WLo_spec67 (fm := fm) fa ha0 ha1
  exact ⟨h1, h2, h3, h4, h5, a64_le65 he⟩

end Mathri.Atan
