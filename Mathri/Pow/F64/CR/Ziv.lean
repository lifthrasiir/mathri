/-
Ziv's test of the fast path of the correctly rounded binary64 `pow`, with a width that grows with
`|th|`:

* `pc_ziv`: Ziv's rounding test on a positive `y ∈ [1/4, 2]`, for a width `E` from about `2^-62`
  up to `2^-40`: if `h + l` is within `δ ≤ E·y/2` of `y` and `|l| ≤ y/2^11`, the roundings
  `RN(h + RN(l ∓ RN(h·E)))` bracket `RN(y)`; when they agree they are `RN(y)`.
* `pc_comp`: the kernel's error (`55·2^-69`, relative) and an error `d ≤ 2^-40` in the exponent
  together: within `(56·2^-69 + 7d/10)·T`.
-/
module

import Mathri.Pow.F64.Core
import Mathri.Exp2.F64.CR.Fast
public import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Sin Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Ziv's test -/

set_option maxRecDepth 20000 in
/-- **Ziv's rounding test** on a positive `y ∈ [1/4, 2]`, for a width `E` from about `2^-62` up to
`2^-40`. -/
theorem pc_ziv {h l E : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE1 : 1 / 2 ^ 62 - 1 / 2 ^ 110 ≤ val E) (hE2 : val E ≤ 1 / 2 ^ 40)
    (hy : |val h + val l - y| ≤ δ) (hδ : δ ≤ val E * y / 2)
    (hl : |val l| ≤ y / 2 ^ 11) (hlow : 1 / 4 ≤ y) (hy1 : y ≤ 2)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set H := val h with hHd
  set L := val l with hLd
  set Ev := val E with hEvd
  have hE0 : 0 ≤ Ev := le_trans (by norm_num) hE1
  have hy0 : 0 ≤ y := by linarith only [hlow]
  set A := Ev * y with hAd
  have hA1 : A ≤ 1 / 2 ^ 39 := by
    have := mul_le_mul hE2 hy1 hy0 (by norm_num)
    linarith only [this]
  have hA0 : y / 2 ^ 62 - y / 2 ^ 110 ≤ A := by
    have := mul_le_mul_of_nonneg_right hE1 hy0
    linarith only [this]
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hlb1, hlb2⟩ := abs_le.1 hl
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hy
  have hp : 1 / 8 ≤ H := by linarith only [hyb1, hδ, hA1, hlb2, hlow]
  have hH : H ≤ 3 := by linarith only [hyb2, hδ, hA1, hlb1, hy1, hδ0]
  -- `H·Ev ≥ A - δ·Ev - A/2^11`
  have hHE : (y - δ - y / 2 ^ 11) * Ev ≤ H * Ev :=
    mul_le_mul_of_nonneg_right (by linarith only [hyb1, hlb2]) hE0
  have e1 : (y - δ - y / 2 ^ 11) * Ev = A - δ * Ev - A / 2 ^ 11 := by rw [hAd]; ring
  have hδE : δ * Ev ≤ δ / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_left hE2 hδ0; linarith only [this]
  have hHE3 : H * Ev ≤ 3 / 2 ^ 40 := by
    have := mul_le_mul hH hE2 hE0 (by norm_num); linarith only [this]
  have hHE0 : 0 ≤ H * Ev := mul_nonneg (by linarith only [hp]) hE0
  have fe : Fin64 (h * E) := mul_fin fh fE (le_2_1023 (by
    rw [abs_of_nonneg hHE0]; linarith only [hHE3]))
  have ee : |val (h * E) - H * Ev| ≤ u * |H * Ev| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hu, abs_of_nonneg hHE0] at ee
  set ev := val (h * E) with hev
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  have hev0 : 0 ≤ ev := by
    linarith only [hey1, hHE, e1, hδE, hA0, hδ, hy0, hη, hlow]
  have be : |ev| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hey1, hey2, hHE3, hHE0, hη]
  have hL1 : |L| ≤ 1 := by linarith only [hl, hy1]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (le_2_1023 (by
    have := abs_sub L ev; linarith only [this, hL1, be]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (le_2_1023 (by
    have := abs_add_le L ev; linarith only [this, hL1, be]))
  have r1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have r2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at r1 r2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  rw [abs_of_nonneg hev0] at a1 a2
  have b1 : |val (l - h * E)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (l - h * E)) (L - ev)
    linarith only [this, r1, a1, hL1, be, hη, abs_of_nonneg hev0]
  have b2 : |val (l + h * E)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (l + h * E)) (L + ev)
    linarith only [this, r2, a2, hL1, be, hη, abs_of_nonneg hev0]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (le_8_1023 (by
    rw [← hHd]
    have := abs_add_le H (val (l - h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (le_8_1023 (by
    rw [← hHd]
    have := abs_add_le H (val (l + h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 r1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 r2
  -- `ev·(1 - u) ≥ δ + u·|L| + η`
  have key : δ + 1 / 9007199254740992 * |L| + 2 * η ≤ ev - 1 / 9007199254740992 * ev := by
    have hevl : ev ≤ 1 / 2 ^ 38 := by linarith only [hey2, hHE3, hη]
    linarith only [hey1, hHE, e1, hδE, hA0, hA1, hδ, hy0, hη, hl, hevl, hev0, hHE0, hHE3, hlow]
  have c1 : H + d1 ≤ y := by
    linarith only [h1b2, a1, key, hyb2]
  have c2 : y ≤ H + d2 := by
    linarith only [h2b1, a2, key, hyb1]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

/-! ## The two errors together -/

/-- **The kernel's error and the exponent's together**: within `(56·2^-69 + 7d/10)·T`. -/
theorem pc_comp {A S T Xt Xe d : ℝ} {ie : ℤ} (hS : S = 2 ^ (Xt - ie)) (hT : T = 2 ^ (Xe - ie))
    (hA : |A - S| ≤ 55 / 2 ^ 69 * S) (hd : |Xt - Xe| ≤ d) (hd1 : d ≤ 1 / 2 ^ 40) :
    |A - T| ≤ (56 / 2 ^ 69 + 7 / 10 * d) * T := by
  have hT0 : 0 < T := by rw [hT]; exact Mathri.Real.two_rpow_pos _
  set q := (2 : ℝ) ^ (Xt - Xe) with hq
  have hST : S = T * q := by
    rw [hS, hT, hq, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hL1 : Real.log 2 < 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  set m := |(Xt - Xe) * Real.log 2| with hmd
  have hm : m ≤ 6931472 / 10000000 * d := by
    rw [hmd, abs_mul, abs_of_pos hL0]
    have := mul_le_mul hd hL1.le hL0.le hd0
    linarith only [this]
  have hm0 : 0 ≤ m := abs_nonneg _
  have hq1 : |q - 1| ≤ 6932 / 10000 * d := by
    have h := two_rpow_small (a := Xt - Xe) (hd.trans (by linarith only [hd1]))
    have hsq : ((Xt - Xe) * Real.log 2) ^ 2 ≤ m * (1 / 2 ^ 40) := by
      rw [← sq_abs, ← hmd, sq]
      exact mul_le_mul_of_nonneg_left (by linarith only [hm, hd1]) hm0
    have hmd' : m * (1 / 2 ^ 40) ≤ 6931472 / 10000000 * d * (1 / 2 ^ 40) :=
      mul_le_mul_of_nonneg_right hm (by norm_num)
    have e : q - 1 = (q - (1 + (Xt - Xe) * Real.log 2)) + (Xt - Xe) * Real.log 2 := by ring
    rw [e]
    have := abs_add_le (q - (1 + (Xt - Xe) * Real.log 2)) ((Xt - Xe) * Real.log 2)
    linarith only [this, h, hsq, hm, hmd', hd0]
  have hAT : A - T = (A - S) + T * (q - 1) := by rw [hST]; ring
  rw [hAT]
  have h1 := abs_add_le (A - S) (T * (q - 1))
  have h2 : |T * (q - 1)| ≤ T * (6932 / 10000 * d) := by
    rw [abs_mul, abs_of_pos hT0]; exact mul_le_mul_of_nonneg_left hq1 hT0.le
  have h3 : S ≤ T * (1 + 1 / 2 ^ 40) := by
    rw [hST]; apply mul_le_mul_of_nonneg_left _ hT0.le
    have := (abs_le.1 hq1).2; linarith only [this, hd1]
  have h4 : 55 / 2 ^ 69 * S ≤ 55 / 2 ^ 69 * (T * (1 + 1 / 2 ^ 40)) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h5 : T * (6932 / 10000 * d) ≤ T * (7 / 10 * d) :=
    mul_le_mul_of_nonneg_left (by linarith only [hd0]) hT0.le
  have e2 : (56 / 2 ^ 69 + 7 / 10 * d) * T = 56 / 2 ^ 69 * T + T * (7 / 10 * d) := by ring
  rw [e2]
  linarith only [h1, h2, h4, h5, hA, hT0]

end Mathri.Pow
