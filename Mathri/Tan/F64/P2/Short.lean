/-
The binary64 `tan` kernel of `Mathri.Tan.F64.P2.ShortRow` is within 4 ulps (`sh2Tan_ok`).

With `N = sin X`, `D = cos X` and `t = N/D`, each row is `RN(v)` with `v` within `2.78e-18 + 2e-18·|N|` of
`N` (`|D|` of `D`), and the quotient is rounded once. In units of `2^-53·|t|`, the three roundings are at
most 3 and the rest `0.025·(1/|N| + 1/|D|)`, which leaves room below 4 where both are at least `0.0312`.
Next to a zero (`|N| < 0.0312`) or a pole (`|D| < 0.0312`), where the rest reaches 2, the roundings are taken by
the binade of what they round, against the binade of `t` (`tan2_small`, `tan2_pole`).
-/
module

public import Mathri.Tan.F64.P2.ShortRow
public import Mathri.Tan.F64.Short
import Mathri.Sin.F64.ShortLow
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.P9.Kernel

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The quotient of `n` near `N` and `d` near `D`, before its rounding. -/
private theorem quot_abs {n d N D en ed : ℝ} (hn : |n - N| ≤ en) (hd : |d - D| ≤ ed) (h : ed < |D|) :
    d ≠ 0 ∧ |n / d - N / D| * (|D| - ed) ≤ en + |N / D| * ed := by
  have hD : D ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt (lt_of_le_of_lt hd h))
  have hd1 : |D| - ed ≤ |d| := by
    have := abs_sub_abs_le_abs_sub D d
    rw [abs_sub_comm] at hd; linarith only [this, hd]
  have hd0 : d ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by linarith only [h]) hd1)
  refine ⟨hd0, ?_⟩
  have e : (n / d - N / D) * d = (n - N) - N / D * (d - D) := by field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg (n / d - N / D))
  rw [← abs_mul, e] at h1
  refine h1.trans ((abs_sub _ _).trans (add_le_add hn ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

/-- Relative errors add up. -/
private theorem quot_rel2 {n d N D a b : ℝ} (hD : D ≠ 0) (hn : |n - N| ≤ a * |N|) (hd : |d - D| ≤ b * |D|)
    (hb : b ≤ 1 / 10 ^ 12) (hab : a + b ≤ 3315 / 10 ^ 19) :
    d ≠ 0 ∧ |n / d - N / D| ≤ 332 / 10 ^ 18 * |N / D| := by
  have hDp := abs_pos.2 hD
  have hlt : b * |D| < |D| := by
    have := mul_le_mul_of_nonneg_right hb hDp.le; linarith only [this, hDp]
  obtain ⟨h0, h⟩ := quot_abs hn hd hlt
  refine ⟨h0, ?_⟩
  have hN : |N| = |N / D| * |D| := by rw [← abs_mul, div_mul_cancel₀ N hD]
  rw [hN] at h
  have h2 : |n / d - N / D| * (1 - b) ≤ (a + b) * |N / D| := by
    refine le_of_mul_le_mul_right ?_ hDp
    linarith only [h]
  have h3 := mul_le_mul_of_nonneg_left (show 1 - 1 / 10 ^ 12 ≤ 1 - b by linarith only [hb])
    (abs_nonneg (n / d - N / D))
  have h4 := mul_le_mul_of_nonneg_right hab (abs_nonneg (N / D))
  linarith only [h2, h3, h4, abs_nonneg (N / D), abs_nonneg (n / d - N / D)]

/-- `|v|` at most `1`, and a little more. -/
private theorem rn_one {v : ℝ} (h : |v| ≤ 1 + 5 / 10 ^ 18) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 54 + 5 / 10 ^ 18 := by
  by_cases h1 : |v| ≤ 1
  · have := rn_grid (v := v) (e := -53) (by norm_num) (by norm_num; exact h1)
    norm_num at this ⊢; linarith only [this]
  · rw [not_le] at h1
    rcases le_total 0 v with h0 | h0
    · rw [abs_of_nonneg h0] at h h1
      have := round_nearest (g := 1) (by simpa using onGrid_int 1 (by norm_num)) v
      rw [abs_sub_comm 1 v, abs_of_nonneg (by linarith only [h1] : 0 ≤ v - 1)] at this
      linarith only [this, h]
    · rw [abs_of_nonpos h0] at h h1
      have := round_nearest (g := -1) (by simpa using onGrid_int (-1) (by norm_num)) v
      rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ -1 - v)] at this
      linarith only [this, h]

private theorem rn_54 {v : ℝ} (h : |v| ≤ 1) : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 54 := by
  have := rn_grid (v := v) (e := -53) (by norm_num) (by norm_num; exact h)
  norm_num at this ⊢; linarith only [this]

/-- What a row with `S ≠ 0` gives: `y = RN(v)` for `v` near `Y`. -/
private def RowNear (y Y : ℝ) : Prop :=
  122 / 10000 ≤ |Y| ∧ ∃ v, y = Model.roundAt fmt v ∧ |v - Y| ≤ 278 / 10 ^ 20 + 1951 / 10 ^ 21 * |Y|

private theorem RowNear.rel {y Y c : ℝ} (h : RowNear y Y) (hc0 : 1 / 100 ≤ c) (hc : c ≤ |Y|) :
    |y - Y| ≤ (278 / 10 ^ 20 / c + 11300 / 10 ^ 20) * |Y| := by
  obtain ⟨-, v, rfl, hv⟩ := h
  have h1 := weaken_η (roundAt_err v)
  have h2 := abs_le_of_sub hv
  have h3 : 278 / 10 ^ 20 ≤ 278 / 10 ^ 20 / c * |Y| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hc0])]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  rw [show Model.roundAt fmt v - Y = (Model.roundAt fmt v - v) + (v - Y) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, h3, hv, hc, hc0]

/-- The rounding of the quotient, and the bound in ulps of `t`. -/
private theorem tan2_end {q t W U : ℝ} (hq : |q - t| ≤ W) (hW : W + (1 / 9007199254740992 * (|t| + W) + 1 / 2 ^ 200) ≤ U) :
    |Model.roundAt fmt q - t| ≤ U := by
  have h1 := weaken_η (roundAt_err q)
  have h2 := abs_le_of_sub hq
  rw [show Model.roundAt fmt q - t = (Model.roundAt fmt q - q) + (q - t) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, hq, hW]

/-- Both far from `0`, or a row with a zero: the relative bounds suffice. -/
private theorem tan2_mid {n d N D a b : ℝ} (hD : D ≠ 0) (ht : 1 / 2 ^ 62 ≤ |N / D|)
    (hn : |n - N| ≤ a * |N|) (hd : |d - D| ≤ b * |D|)
    (hb : b ≤ 1 / 10 ^ 12) (hab : a + b ≤ 3315 / 10 ^ 19) :
    d ≠ 0 ∧ |n / d - N / D| ≤ |N / D| ∧
      |Model.roundAt fmt (n / d) - N / D| ≤ 2 ^ (2 : ℤ) * ulp (N / D) := by
  obtain ⟨h0, h⟩ := quot_rel2 hD hn hd hb hab
  have hu := ulp_ge (N / D)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  refine ⟨h0, h.trans (by linarith only [abs_nonneg (N / D)]), tan2_end h ?_⟩
  norm_num at hu ⊢
  linarith only [hu, ht]

/-- Next to a zero. -/
private theorem tan2_small {n d N D : ℝ} (h1 : N * N + D * D = 1) (hn : RowNear n N) (hd : RowNear d D)
    (hN : |N| < 312 / 10000) :
    d ≠ 0 ∧ |n / d - N / D| ≤ |N / D| ∧
      |Model.roundAt fmt (n / d) - N / D| ≤ 2 ^ (2 : ℤ) * ulp (N / D) := by
  obtain ⟨hN0, v, rfl, hv⟩ := hn
  obtain ⟨-, w, rfl, hw⟩ := hd
  have hNN : |N| * |N| = N * N := abs_mul_abs_self N
  have hDD : |D| * |D| = D * D := abs_mul_abs_self D
  have hNl := mul_le_mul hN0 hN0 (by norm_num) (abs_nonneg N)
  have hNu := mul_le_mul hN.le hN.le (abs_nonneg N) (by norm_num)
  have hD1 : 9995 / 10000 ≤ |D| := by
    by_contra hc; rw [not_le] at hc
    have := mul_le_mul hc.le hc.le (abs_nonneg D) (by norm_num)
    linarith only [this, hNu, hNN, hDD, h1]
  have hD2 : |D| ≤ 1 - 7 / 10 ^ 5 := by
    by_contra hc; rw [not_le] at hc
    have := mul_le_mul hc.le hc.le (by norm_num) (abs_nonneg D)
    linarith only [this, hNl, hNN, hDD, h1]
  have hD0 : D ≠ 0 := abs_pos.1 (by linarith only [hD1])
  have htD : |N / D| * |D| = |N| := by rw [← abs_mul, div_mul_cancel₀ N hD0]
  have bw := abs_le_of_sub hw
  have ew := rn_54 (v := w) (by linarith only [bw, hD2])
  have bv := abs_le_of_sub hv
  have hd' : |Model.roundAt fmt w - D| ≤ 603 / 10 ^ 19 := by
    rw [show Model.roundAt fmt w - D = (Model.roundAt fmt w - w) + (w - D) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ew, hw, hD2]
  have ht0 := abs_nonneg (N / D)
  have ht1 : |N| ≤ (1 - 7 / 10 ^ 5) * |N / D| := by
    rw [← htD, mul_comm]; exact mul_le_mul_of_nonneg_right hD2 ht0
  have ht2 : 9995 / 10000 * |N / D| ≤ |N| := by
    rw [← htD, mul_comm]; exact mul_le_mul_of_nonneg_left hD1 ht0
  have ht3 : 122 / 10000 ≤ |N / D| := by linarith only [ht1, hN0]
  have key : ∀ en, |Model.roundAt fmt v - N| ≤ en → Model.roundAt fmt w ≠ 0 ∧
      9994 / 10000 * |Model.roundAt fmt v / Model.roundAt fmt w - N / D| ≤ en + |N / D| * (603 / 10 ^ 19) :=
    fun en hen => by
      obtain ⟨a, b⟩ := quot_abs hen hd' (by linarith only [hD1])
      refine ⟨a, le_trans ?_ b⟩
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hD1]) (abs_nonneg _)
  by_cases ht : |N / D| < 1 / 2 ^ 6
  · have ev := rn_6 (v := v) (by linarith only [bv, ht1, ht])
    obtain ⟨a, b⟩ := key (3679 / 10 ^ 21) (by
      rw [show Model.roundAt fmt v - N = (Model.roundAt fmt v - v) + (v - N) by ring]
      refine (abs_add_le _ _).trans ?_; linarith only [ev, hv, ht1, ht])
    have hW : |Model.roundAt fmt v / Model.roundAt fmt w - N / D| ≤ 463 / 10 ^ 20 := by linarith only [b, ht]
    have hu := ulp_ge_pow (v := N / D) (E := -7) (by norm_num; linarith only [ht3])
    refine ⟨a, hW.trans (by linarith only [ht3]), tan2_end hW ?_⟩
    norm_num at hu ⊢; linarith only [hu, ht]
  · rw [not_lt] at ht
    have ev := weaken_η (roundAt_err v)
    obtain ⟨a, b⟩ := key (631 / 10 ^ 20) (by
      rw [show Model.roundAt fmt v - N = (Model.roundAt fmt v - v) + (v - N) by ring]
      refine (abs_add_le _ _).trans ?_; linarith only [ev, bv, hv, hN])
    have ht4 : |N / D| ≤ 3122 / 10 ^ 5 := by linarith only [ht2, hN]
    have hW : |Model.roundAt fmt v / Model.roundAt fmt w - N / D| ≤ 821 / 10 ^ 20 := by linarith only [b, ht4]
    have hu := ulp_ge_pow (v := N / D) (E := -6) (by norm_num at ht ⊢; exact ht)
    refine ⟨a, hW.trans (by linarith only [ht3]), tan2_end hW ?_⟩
    norm_num at hu ⊢; linarith only [hu, ht4]

/-- Next to a pole. -/
private theorem tan2_pole {n d N D : ℝ} (h1 : N * N + D * D = 1) (hn : RowNear n N) (hd : RowNear d D)
    (hD : |D| < 312 / 10000) :
    d ≠ 0 ∧ |n / d - N / D| ≤ |N / D| ∧
      |Model.roundAt fmt (n / d) - N / D| ≤ 2 ^ (2 : ℤ) * ulp (N / D) := by
  obtain ⟨-, v, rfl, hv⟩ := hn
  obtain ⟨hDl, w, rfl, hw⟩ := hd
  have hNN : |N| * |N| = N * N := abs_mul_abs_self N
  have hDD : |D| * |D| = D * D := abs_mul_abs_self D
  have hDl2 := mul_le_mul hDl hDl (by norm_num) (abs_nonneg D)
  have hDu := mul_le_mul hD.le hD.le (abs_nonneg D) (by norm_num)
  have hN1 : 9995 / 10000 ≤ |N| := by
    by_contra hc; rw [not_le] at hc
    have := mul_le_mul hc.le hc.le (abs_nonneg N) (by norm_num)
    linarith only [this, hDu, hNN, hDD, h1]
  have hN2 : |N| ≤ 1 - 7 / 10 ^ 5 := by
    by_contra hc; rw [not_le] at hc
    have := mul_le_mul hc.le hc.le (by norm_num) (abs_nonneg N)
    linarith only [this, hDl2, hNN, hDD, h1]
  have hD0 : D ≠ 0 := abs_pos.1 (by linarith only [hDl])
  have htD : |N / D| * |D| = |N| := by rw [← abs_mul, div_mul_cancel₀ N hD0]
  have bv := abs_le_of_sub hv
  have ev := rn_54 (v := v) (by linarith only [bv, hN2])
  have hn' : |Model.roundAt fmt v - N| ≤ 603 / 10 ^ 19 := by
    rw [show Model.roundAt fmt v - N = (Model.roundAt fmt v - v) + (v - N) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ev, hv, hN2]
  have ht0 := abs_nonneg (N / D)
  have bw := abs_le_of_sub hw
  have ew := weaken_η (roundAt_err w)
  have ht1 : |N / D| * (122 / 10000) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hDl ht0; linarith only [this, htD, hN2]
  have ht2 : 32 ≤ |N / D| := by
    have := mul_le_mul_of_nonneg_left hD.le ht0; linarith only [this, htD, hN1]
  -- the rounding of `d` in proportion to `|D|`
  have hd' : |Model.roundAt fmt w - D| ≤ 285 / 10 ^ 20 + 11103 / 10 ^ 20 * |D| := by
    rw [show Model.roundAt fmt w - D = (Model.roundAt fmt w - w) + (w - D) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ew, bw, hw, hD]
  obtain ⟨a, b⟩ := quot_abs hn' hd' (by linarith only [hDl])
  refine ⟨a, ?_⟩
  set W := |Model.roundAt fmt v / Model.roundAt fmt w - N / D| with hWd
  have hW0 : 0 ≤ W := abs_nonneg _
  have b1 : |N / D| * (285 / 10 ^ 20 + 11103 / 10 ^ 20 * |D|) =
      285 / 10 ^ 20 * |N / D| + 11103 / 10 ^ 20 * |N| := by rw [← htD]; ring
  rw [b1] at b
  by_cases ht : 64 ≤ |N / D|
  · have hW : W ≤ 333 / 10 ^ 16 := by
      have := mul_le_mul_of_nonneg_left (show 12199 / 10 ^ 6 ≤ |D| - (285 / 10 ^ 20 + 11103 / 10 ^ 20 * |D|) by
        linarith only [hDl]) hW0
      linarith only [this, b, ht1, hN2]
    have hu := ulp_ge_pow (v := N / D) (E := 6) (by norm_num; exact ht)
    refine ⟨hW.trans (by linarith only [ht]), tan2_end hW ?_⟩
    norm_num at hu ⊢; linarith only [hu, ht1]
  · rw [not_le] at ht
    have hDl' : 15617 / 10 ^ 6 ≤ |D| := by
      have := mul_le_mul_of_nonneg_right ht.le (abs_nonneg D); linarith only [this, htD, hN1]
    have hW : W ≤ 2265 / 10 ^ 17 := by
      have := mul_le_mul_of_nonneg_left (show 156169 / 10 ^ 7 ≤ |D| - (285 / 10 ^ 20 + 11103 / 10 ^ 20 * |D|) by
        linarith only [hDl']) hW0
      linarith only [this, b, ht, hN2]
    have hu := ulp_ge_pow (v := N / D) (E := 5) (by norm_num; exact ht2)
    refine ⟨hW.trans (by linarith only [ht2]), ?_⟩
    by_cases hq : |Model.roundAt fmt v / Model.roundAt fmt w| ≤ 64
    · have hr := rn_grid (v := Model.roundAt fmt v / Model.roundAt fmt w) (e := -47) (by norm_num)
        (by norm_num; exact hq)
      rw [show Model.roundAt fmt (Model.roundAt fmt v / Model.roundAt fmt w) - N / D =
        (Model.roundAt fmt (Model.roundAt fmt v / Model.roundAt fmt w) - Model.roundAt fmt v / Model.roundAt fmt w) +
          (Model.roundAt fmt v / Model.roundAt fmt w - N / D) by ring]
      refine (abs_add_le _ _).trans ?_
      norm_num at hu hr ⊢; linarith only [hu, hr, hW]
    · -- then `t` is next to `64`, `|D| < 2^-6`, and `d` is rounded in the lower binade
      rw [not_le] at hq
      have hq1 := abs_le_of_sub (show |Model.roundAt fmt v / Model.roundAt fmt w - N / D| ≤ W from le_rfl)
      have hD6 : |D| ≤ 15624 / 10 ^ 6 := by
        by_contra hc; rw [not_le] at hc
        have := mul_le_mul (show 64 - 1 / 10 ^ 9 ≤ |N / D| by linarith only [hq, hq1, hW]) hc.le (by norm_num) ht0
        linarith only [this, htD, hN2]
      have ew' := rn_6 (v := w) (by linarith only [bw, hD6])
      have hd'' : |Model.roundAt fmt w - D| ≤ 368 / 10 ^ 20 := by
        rw [show Model.roundAt fmt w - D = (Model.roundAt fmt w - w) + (w - D) by ring]
        refine (abs_add_le _ _).trans ?_; linarith only [ew', hw, hD6]
      obtain ⟨-, b'⟩ := quot_abs hn' hd'' (by linarith only [hDl])
      rw [← hWd] at b'
      have hW' : W ≤ 1896 / 10 ^ 17 := by
        have := mul_le_mul_of_nonneg_left (show 156169 / 10 ^ 7 ≤ |D| - 368 / 10 ^ 20 by
          linarith only [hDl']) hW0
        linarith only [this, b', ht]
      refine tan2_end (hWd ▸ hW') ?_
      norm_num at hu ⊢; linarith only [hu, ht]

/-- **The quotient of two rows is within 4 ulps.** -/
private theorem tan2_quot {n d N D : ℝ} (h1 : N * N + D * D = 1) (hD0 : 1 / 2 ^ 61 ≤ |D|)
    (hN0 : 1 / 2 ^ 61 ≤ |N|)
    (hn : (|N| ≤ 13 / 1000 ∧ |n - N| ≤ 2526 / 10 ^ 19 * |N|) ∨ RowNear n N)
    (hd : (|D| ≤ 13 / 1000 ∧ |d - D| ≤ 2526 / 10 ^ 19 * |D|) ∨ RowNear d D) :
    d ≠ 0 ∧ |n / d - N / D| ≤ |N / D| ∧
      |Model.roundAt fmt (n / d) - N / D| ≤ 2 ^ (2 : ℤ) * ulp (N / D) := by
  have hNN : |N| * |N| = N * N := abs_mul_abs_self N
  have hDD : |D| * |D| = D * D := abs_mul_abs_self D
  have hD : D ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) hD0)
  have hN1 : |N| ≤ 1 := by
    by_contra hc; rw [not_le] at hc
    have := mul_lt_mul'' hc hc zero_le_one zero_le_one; linarith only [this, hNN, h1, mul_self_nonneg D]
  have hD1 : |D| ≤ 1 := by
    by_contra hc; rw [not_le] at hc
    have := mul_lt_mul'' hc hc zero_le_one zero_le_one; linarith only [this, hDD, h1, mul_self_nonneg N]
  have ht : 1 / 2 ^ 62 ≤ |N / D| := by
    rw [abs_div, le_div_iff₀ (abs_pos.2 hD)]; linarith only [hN0, hD1]
  -- the large one of a row with a zero
  have big : ∀ {y Y : ℝ}, RowNear y Y → |Y| ≤ 1 → 999 / 1000 ≤ |Y| → |y - Y| ≤ 655 / 10 ^ 19 * |Y| :=
    fun {y Y} h hY hY1 => by
      obtain ⟨-, v, rfl, hv⟩ := h
      have := abs_le_of_sub hv
      have e := rn_one (v := v) (by linarith only [this, hY])
      rw [show Model.roundAt fmt v - Y = (Model.roundAt fmt v - v) + (v - Y) by ring]
      refine (abs_add_le _ _).trans ?_; linarith only [e, hv, hY1]
  have cbig : ∀ {A B : ℝ}, |A| * |A| + |B| * |B| = 1 → |A| ≤ 13 / 1000 → 999 / 1000 ≤ |B| :=
    fun {A B} h hA => by
      by_contra hc; rw [not_le] at hc
      have a := mul_le_mul hA hA (abs_nonneg _) (by norm_num)
      have b := mul_le_mul hc.le hc.le (abs_nonneg _) (by norm_num)
      linarith only [a, b, h]
  rcases hn with ⟨hNs, hn⟩ | hn
  · have hD9 := cbig (A := N) (B := D) (by rw [hNN, hDD, h1]) hNs
    rcases hd with ⟨hDs, -⟩ | hd
    · linarith only [hDs, hD9]
    · exact tan2_mid hD ht hn (big hd hD1 hD9) (by norm_num) (by norm_num)
  rcases hd with ⟨hDs, hd⟩ | hd
  · have hN9 := cbig (A := D) (B := N) (by rw [hNN, hDD, add_comm, h1]) hDs
    exact tan2_mid hD ht (big hn hN1 hN9) hd (by norm_num) (by norm_num)
  by_cases c1 : |N| < 312 / 10000
  · exact tan2_small h1 hn hd c1
  by_cases c2 : |D| < 312 / 10000
  · exact tan2_pole h1 hn hd c2
  rw [not_lt] at c1 c2
  by_cases c3 : 7 / 10 ≤ |N|
  · exact tan2_mid hD ht (hn.rel (by norm_num) c3) (hd.rel (by norm_num) c2) (by norm_num)
      (by norm_num)
  · rw [not_le] at c3
    have c4 : 7 / 10 ≤ |D| := by
      by_contra hc; rw [not_le] at hc
      have a := mul_le_mul c3.le c3.le (abs_nonneg _) (by norm_num)
      have b := mul_le_mul hc.le hc.le (abs_nonneg _) (by norm_num)
      linarith only [a, b, h1, hNN, hDD]
    exact tan2_mid hD ht (hn.rel (by norm_num) c1) (hd.rel (by norm_num) c4) (by norm_num)
      (by norm_num)

/-- A row's error in the form `tan2_quot` asks. -/
private theorem row_near {y S Y ρ : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) (hYρ : 99 / 100 * |ρ| ≤ |Y|)
    (hYS : |S| ≤ 2011 / 1000 * |Y|) (hY0 : 1 / 2 ^ 61 ≤ |Y|) (hSY : S = 0 → |Y| ≤ |ρ|)
    (h : (S = 0 ∧ |y - Y| ≤ 2499 / 10 ^ 19 * |ρ| + 3 / 10 ^ 38) ∨
      (2453 / 100000 ≤ |S| ∧ 122 / 10000 ≤ |Y| ∧
        ∃ v, y = Model.roundAt fmt v ∧ |v - Y| ≤ 278 / 10 ^ 20 + 97 / 10 ^ 20 * |S|)) :
    (|Y| ≤ 13 / 1000 ∧ |y - Y| ≤ 2526 / 10 ^ 19 * |Y|) ∨ RowNear y Y := by
  rcases h with ⟨h0, h⟩ | ⟨-, h1, v, hv, h⟩
  · have := hSY h0
    left; exact ⟨by linarith only [this, hρ], by linarith only [h, hYρ, hY0]⟩
  · right; exact ⟨h1, v, hv, by linarith only [h, hYS, abs_nonneg Y]⟩

/-- **The kernel is within 4 ulps.** -/
theorem sh2Tan_ok {T : D1Tab} (hT : ShTab T) : ShTanOK (sh2Tan T.ws) 2 := fun {i kf rh K k ρ} h hS hC => by
  have R := sh_row hT h.idx
  have hp := sh2tP_ok h
  have h1 := Real.sin_sq_add_cos_sq (K * Real.pi / 128)
  rw [sq, sq] at h1
  obtain ⟨a1, a2⟩ := sh_rel K h.hρ
  obtain ⟨b1, b2⟩ := sh_rel_cos K h.hρ
  obtain ⟨fn, en⟩ := sh2tRow_spec R h1 h.bρ hp
  obtain ⟨fd, ed⟩ := sh2tRow_spec R.swap (by rw [neg_mul_neg, add_comm]; exact h1) h.bρ hp
  rw [← Real.sin_add] at en
  rw [neg_mul, ← sub_eq_add_neg, ← Real.cos_add] at ed
  have hρs : ∀ A : ℝ, |A| ≤ 1 → |A * Real.sin ρ| ≤ |ρ| := fun A hA => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hA).trans Real.abs_sin_le_abs
  have en' := row_near h.bρ a1 a2 hS (fun h0 => by
    rw [Real.sin_add, h0, zero_mul, zero_add]; exact hρs _ (Real.abs_cos_le_one _)) en
  have ed' := row_near h.bρ b1 b2 hC (fun h0 => by
    rw [Real.cos_add, h0, zero_mul, zero_sub, abs_neg]; exact hρs _ (Real.abs_sin_le_one _)) ed
  obtain ⟨d0, w, e⟩ := tan2_quot (by
    have := Real.sin_sq_add_cos_sq (K * Real.pi / 128 + ρ); rw [sq, sq] at this; exact this) hC hS en' ed'
  have hTb : |Real.sin (K * Real.pi / 128 + ρ) / Real.cos (K * Real.pi / 128 + ρ)| ≤ 2 ^ 61 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one (K * Real.pi / 128 + ρ); linarith only [this, hC]
  have fq : Fin64 (sh2Tan T.ws i kf rh) := div_fin fn fd d0 (fin_le (by
    have := abs_le_of_sub w; linarith only [this, hTb]))
  refine ⟨fq, ?_⟩
  unfold sh2Tan at fq ⊢
  rw [div_val fd fq, Real.tan_eq_sin_div_cos]
  exact e

end Mathri.Tan
