/-
Ziv's rounding test with a margin close to the error: `zivPi`, with `e = RN(h·40·2^-69)`, accepts a pair
`(h, l)` within `38·2^-69·|y|` of `y`, for `|l| ≤ 2^-18·|y|`, which makes the rounding
of `l ± e` harmless. The fast paths of `atanpi`, `asinpi`, `acospi` and `atan2pi` multiply the pair of `atan`,
`asin`, `acos` or `atan2` (within `37·2^-69`) by `1/π`, which adds at most `2^-72`.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.Sin.F32.CR.Fast

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Sin

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Ziv's rounding test.** If `h + l` is within `38·2^-69·|y|` of `y`, `|l| ≤ 2^-18·|y|` and
`2^-61 ≤ |y| ≤ 2048`, then `RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·40·2^-69)`, bracket
`RN(y)`: when they agree, they are `RN(y)`. -/
theorem zivPi {h l E : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = 5 / 2 ^ 66) (hy : |val h + val l - y| ≤ 38 / 2 ^ 69 * |y|)
    (hl : |val l| ≤ 1 / 2 ^ 18 * |y|) (hlow : 1 / 2 ^ 61 ≤ |y|) (hy1 : |y| ≤ 2048)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  -- `|h|` against `|y|`
  have hHy : |y| ≤ (1 + 1 / 2 ^ 17) * |val h| := by
    have := abs_sub_abs_le_abs_sub y (val h + val l)
    rw [abs_sub_comm] at this
    have := abs_add_le (val h) (val l)
    linarith
  have hHl : 1 / 2 ^ 62 ≤ |val h| := by linarith only [hlow, hHy]
  have hH : |val h| ≤ 4100 := by
    have := abs_le_of_sub hy; have := abs_add_le (val h) (val l)
    have := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have hL1 : |val l| ≤ 1 := by linarith only [hl, hy1]
  have fe : Fin64 (h * E) := mul_fin fh fE (fin_le (by
    rw [hE, abs_mul]; norm_num; linarith only [hH]))
  have ee : |val (h * E) - val h * val E| ≤ u * |val h * val E| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hE, hu] at ee
  set H := val h with hHd
  set L := val l with hLd
  set ev := val (h * E) with hev
  have hhE : |H * (5 / 2 ^ 66)| = 5 / 2 ^ 66 * |H| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2 ^ 66), mul_comm]
  rw [hhE] at ee
  have be : |ev| ≤ (5 / 2 ^ 66 + 1 / 2 ^ 115) * |H| + η := by
    have := abs_le_of_sub ee; rw [hhE] at this; linarith only [this, abs_nonneg H]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (fin_le (by
    have := abs_sub L ev; linarith only [hη, hH, hL1, be, this]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (fin_le (by
    have := abs_add_le L ev; linarith only [hη, hH, hL1, be, this]))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  have b1 : |val (l - h * E)| ≤ 3 := by have := abs_le_of_sub e1; linarith only [hη, hH, hL1, be, a1, this]
  have b2 : |val (l + h * E)| ≤ 3 := by have := abs_le_of_sub e2; linarith only [hη, hH, hL1, be, a2, this]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (fin_le (by
    have := abs_add_le H (val (l - h * E)); linarith only [hH, b1, this]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (fin_le (by
    have := abs_add_le H (val (l + h * E)); linarith only [hH, b2, this]))
  refine ⟨g1, ?_⟩
  have hη' : η ≤ 1 / 2 ^ 138 * |H| := by
    have := mul_le_mul_of_nonneg_left hHl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 138)
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 138 * (1 / 2 ^ 62) := by norm_num
    linarith
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  obtain ⟨hlb1, hlb2⟩ := abs_le.1 hl
  have v1 := add_val g1
  have v2 := add_val g2
  rcases lt_trichotomy H 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at hHy hη' hey1 hey2 be
    have hyn : y < 0 := by
      by_contra hc; push Not at hc
      rw [abs_of_nonneg hc] at hHy hlow hyb1 hyb2 hlb1 hlb2; linarith only [hyb1, hlb2, hn, hc]
    rw [abs_of_neg hyn] at hyb1 hyb2 hHy hlb1 hlb2 hl
    have c1 : H + d2 ≤ y := by linarith only [hl, be, a2, hη', hyb2, hey2, h2b2, hlb1, hyn]
    have c2 : y ≤ H + d1 := by linarith only [hl, be, a1, hη', hyb1, hey2, h1b1, hlb1, hyn]
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m2; rw [← v2, ← heq] at m1
    exact le_antisymm m1 m2
  · exfalso; rw [h0, abs_zero] at hHl; norm_num at hHl
  · rw [abs_of_pos hp] at hHy hη' hey1 hey2 be
    have hyp : 0 < y := by
      by_contra hc; push Not at hc
      rw [abs_of_nonpos hc] at hHy hlow hyb1 hyb2 hlb1 hlb2; linarith only [hyb2, hlb1, hp, hc]
    rw [abs_of_pos hyp] at hyb1 hyb2 hHy hlb1 hlb2 hl
    have c1 : H + d1 ≤ y := by linarith only [hl, be, a1, hη', hyb2, hey1, h1b2, hlb2, hyp]
    have c2 : y ≤ H + d2 := by linarith only [hl, be, a2, hη', hyb1, hey1, h2b1, hlb2, hyp]
    have m1 := Model.roundAt_mono fmt c1
    have m2 := Model.roundAt_mono fmt c2
    rw [← v1] at m1; rw [← v2, ← heq] at m2
    exact le_antisymm m1 m2

end Mathri.Atanpi
