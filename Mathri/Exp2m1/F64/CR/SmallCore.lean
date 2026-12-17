/-
The error of the small path of the correctly rounded binary64 `2^x - 1` on reals (`sm_core`): with
`z = zh`, `d = x·log 2 - zh` within `a·2^-105` of `zl` (`a = |x|`), `expm1`'s pair `s + l₀` within
`D₀` of `E₀ = e^z - 1` and its width `w₀`, the computed `l = RN(l₀ + RN(zl + RN(zl·RN(s + l₀))))` and
`w = RN(RN(w₀·(2 + 2^-46)) + RN(|z|·2^-100))` keep Ziv's test: `s + l` is within
`δ = D₀ + |l₀ + c|/2^53 + 2^-200 + a/2^103` of `E₀ + (1 + E₀)·(e^d - 1) = e^(z + d) - 1`, and
`δ + (|l| + w)/2^53 + 2^-200 ≤ w`. Doubling `w₀` covers the second rounding of `l₀` and of `l`; the
`2^-46·w₀` the roundings of `w`; `|z|·2^-100` the rest, all below `2^-102.4·a`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace Mathri.Exp2m1

/-- A rounding error, as `Mathri.F64.weaken_η` gives it. -/
abbrev RE (r z : ℝ) : Prop := |r - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200

theorem re_abs {r z : ℝ} (h : RE r z) : |r| ≤ |z| * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
  have := abs_sub_abs_le_abs_sub r z
  unfold RE at h; linarith only [this, h]

private theorem re_lo {r z : ℝ} (h : RE r z) (hz : 0 ≤ z) : z * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200 ≤ r ∧
    r ≤ z * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
  unfold RE at h
  rw [abs_of_nonneg hz] at h
  have := abs_le.1 h
  constructor <;> linarith only [this.1, this.2]

set_option maxHeartbeats 400000 in
/-- **The small path's error and Ziv's margin.** -/
theorem sm_core {a z d zl E0 s l0 w0 D0 q m c l wK wk w : ℝ}
    (ha0 : 1 / 2 ^ 53 ≤ a) (ha1 : a ≤ 1 / 8) (hz0 : a * (69 / 100) ≤ |z|) (hz1 : |z| ≤ 1 / 16)
    (hzl : |zl| ≤ a / 2 ^ 52) (hd : |d - zl| ≤ a / 2 ^ 105) (hE0 : |E0| ≤ 1 / 15)
    (hP : |s + l0 - E0| ≤ D0) (hD0 : 0 ≤ D0) (hD1 : D0 ≤ 1 / 2 ^ 60)
    (hW : D0 + (|l0| + w0) / 2 ^ 53 + 1 / 2 ^ 200 ≤ w0) (hw01 : w0 ≤ 1) (hl01 : |l0| ≤ 1)
    (hq : RE q (s + l0)) (hm : RE m (zl * q)) (hc : RE c (zl + m)) (hl : RE l (l0 + c))
    (hwK : RE wK (w0 * (2 + 1 / 2 ^ 46))) (hwk : RE wk (|z| * (1 / 2 ^ 100))) (hw : RE w (wK + wk)) :
    |s + l - (E0 + (1 + E0) * (Real.exp d - 1))| ≤ D0 + |l0 + c| / 2 ^ 53 + 1 / 2 ^ 200 + a / 2 ^ 103 ∧
      D0 + |l0 + c| / 2 ^ 53 + 1 / 2 ^ 200 + a / 2 ^ 103 + (|l| + w) / 2 ^ 53 + 1 / 2 ^ 200 ≤ w ∧
      0 ≤ w ∧ w ≤ 4 ∧ |l| ≤ 2 := by
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have h200 : (1 : ℝ) / 2 ^ 200 ≤ a / 2 ^ 147 := by
    have : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 53 / 2 ^ 147 := by norm_num
    rw [this]; exact div_le_div_of_nonneg_right ha0 (by norm_num)
  have hw0 : 0 ≤ w0 := by
    have := abs_nonneg l0; linarith only [hW, hD0, this]
  have hl0w : |l0| ≤ 2 ^ 53 * w0 := by linarith only [hW, hD0, hw0]
  -- `q`, `m`, `c`
  have b1 : |s + l0| ≤ 1 / 15 + 1 / 2 ^ 60 := by
    have := abs_sub_abs_le_abs_sub (s + l0) E0
    linarith only [this, hP, hE0, hD1]
  have bq := re_abs hq
  have bq1 : |q| ≤ 1 / 14 := by
    linarith only [bq, b1]
  have bqE : |q - E0| ≤ 1 / 2 ^ 56 := by
    have e : q - E0 = (q - (s + l0)) + (s + l0 - E0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    unfold RE at hq
    linarith only [hq, hP, hD1, b1]
  have bzq : |zl * q| ≤ a / 2 ^ 52 * (1 / 14) := by
    rw [abs_mul]; exact mul_le_mul hzl bq1 (abs_nonneg _) (by positivity)
  have bm := re_abs hm
  have bm1 : |m| ≤ a / 2 ^ 52 * (73 / 1000) := by
    linarith only [bm, bzq, h200, hapos]
  have bzm : |zl + m| ≤ a / 2 ^ 52 * (1073 / 1000) := by
    have := abs_add_le zl m; linarith only [this, hzl, bm1]
  have bc := re_abs hc
  have bc1 : |c| ≤ a / 2 ^ 52 * (108 / 100) := by
    linarith only [bc, bzm, h200, hapos]
  -- `c` against `zl·(1 + E0)`
  have ec : |c - (zl + zl * E0)| ≤ a / 2 ^ 105 * (13 / 10) := by
    have e : c - (zl + zl * E0) = (c - (zl + m)) + (m - zl * q) + zl * (q - E0) := by ring
    rw [e]
    have t1 : |zl * (q - E0)| ≤ a / 2 ^ 52 * (1 / 2 ^ 56) := by
      rw [abs_mul]; exact mul_le_mul hzl bqE (abs_nonneg _) (by positivity)
    have t2 := abs_add_le ((c - (zl + m)) + (m - zl * q)) (zl * (q - E0))
    have t3 := abs_add_le (c - (zl + m)) (m - zl * q)
    unfold RE at hc hm
    linarith only [hc, hm, t1, t2, t3, bzm, bzq, h200]
  -- `e^d - 1` against `d`
  have hdb : |d| ≤ a / 2 ^ 51 := by
    have t := abs_sub_abs_le_abs_sub d zl
    have : a / 2 ^ 105 ≤ a / 2 ^ 52 := by gcongr <;> norm_num
    linarith only [t, hd, hzl, this]
  have hd1 : |d| ≤ 1 := by
    have : a / 2 ^ 51 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [ha1]
    linarith only [hdb, this]
  have hexp := Real.abs_exp_sub_one_sub_id_le hd1
  have hd2 : d ^ 2 ≤ a / 2 ^ 105 := by
    have : d ^ 2 = |d| * |d| := by rw [sq, abs_mul_abs_self]
    rw [this]
    have h1 : |d| * |d| ≤ a / 2 ^ 51 * (a / 2 ^ 51) :=
      mul_le_mul hdb hdb (abs_nonneg _) (by positivity)
    nlinarith only [h1, ha1, hapos]
  have e1E : |1 + E0| ≤ 16 / 15 := by
    have := abs_add_le 1 E0; rw [abs_one] at this; linarith only [this, hE0]
  have ecd : |c - (1 + E0) * (Real.exp d - 1)| ≤ a / 2 ^ 103 * (9 / 10) := by
    have e : c - (1 + E0) * (Real.exp d - 1) =
        (c - (zl + zl * E0)) - (1 + E0) * (d - zl) - (1 + E0) * (Real.exp d - 1 - d) := by ring
    rw [e]
    have t1 : |(1 + E0) * (d - zl)| ≤ 16 / 15 * (a / 2 ^ 105) := by
      rw [abs_mul]; exact mul_le_mul e1E hd (abs_nonneg _) (by norm_num)
    have t2 : |(1 + E0) * (Real.exp d - 1 - d)| ≤ 16 / 15 * (a / 2 ^ 105) := by
      rw [abs_mul]; exact mul_le_mul e1E (hexp.trans hd2) (abs_nonneg _) (by norm_num)
    have := abs_sub (c - (zl + zl * E0) - (1 + E0) * (d - zl)) ((1 + E0) * (Real.exp d - 1 - d))
    have := abs_sub (c - (zl + zl * E0)) ((1 + E0) * (d - zl))
    linarith only [‹|c - (zl + zl * E0) - (1 + E0) * (d - zl) - (1 + E0) * (Real.exp d - 1 - d)| ≤ _›,
      ‹|c - (zl + zl * E0) - (1 + E0) * (d - zl)| ≤ _›, ec, t1, t2, hapos]
  -- the error
  have err : |s + l - (E0 + (1 + E0) * (Real.exp d - 1))| ≤
      D0 + |l0 + c| / 2 ^ 53 + 1 / 2 ^ 200 + a / 2 ^ 103 := by
    have e : s + l - (E0 + (1 + E0) * (Real.exp d - 1)) =
        (s + l0 - E0) + (l - (l0 + c)) + (c - (1 + E0) * (Real.exp d - 1)) := by ring
    rw [e]
    have := abs_add_le ((s + l0 - E0) + (l - (l0 + c))) (c - (1 + E0) * (Real.exp d - 1))
    have := abs_add_le (s + l0 - E0) (l - (l0 + c))
    unfold RE at hl
    linarith only [‹|s + l0 - E0 + (l - (l0 + c)) + (c - (1 + E0) * (Real.exp d - 1))| ≤ _›,
      ‹|s + l0 - E0 + (l - (l0 + c))| ≤ _›, hP, hl, ecd, hapos]
  -- the width
  obtain ⟨wK1, wK2⟩ := re_lo hwK (by positivity)
  obtain ⟨wk1, wk2⟩ := re_lo hwk (by positivity)
  have hzp : 0 ≤ |z| := abs_nonneg z
  have hwKk : 0 ≤ wK + wk := by linarith only [wK1, wk1, hw0, hz0, hapos, h200]
  obtain ⟨w1, w2⟩ := re_lo hw hwKk
  have hw4 : w ≤ 4 := by linarith only [w2, wK2, wk2, hw01, hz1, hw0, hzp]
  have hwp : 0 ≤ w := by linarith only [w1, wK1, wk1, hw0, hz0, hapos, h200]
  have bl := re_abs hl
  have bl1 : |l| ≤ 2 := by
    have := abs_add_le l0 c
    linarith only [bl, this, hl01, bc1, ha1, hapos, h200]
  refine ⟨err, ?_, hwp, hw4, bl1⟩
  have hlc := abs_add_le l0 c
  -- `w` from below
  have wlow : w0 * (2 + 1 / 2 ^ 46) * (1 - 1 / 2 ^ 51) + |z| * (1 / 2 ^ 100) * (1 - 1 / 2 ^ 51) -
      3 / 2 ^ 200 ≤ w * (1 - 1 / 2 ^ 53) := by
    linarith only [w1, wK1, wk1, hw0, hzp, hw4, hwp]
  linarith only [wlow, hW, hl0w, bl, hlc, bc1, hz0, hapos, h200, hw0, hD0, abs_nonneg (l0 + c),
    abs_nonneg l0]

end Mathri.Exp2m1
