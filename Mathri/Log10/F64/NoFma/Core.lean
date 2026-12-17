/-
The product by `log10 2` without FMA of the binary64 `log10`, kept as a head and a tail, as `log`'s
(`Mathri.Log.F64.NoFma.Core`)
(`lgHeadD`): for `h + l` within `37·2^-69·|y|` of `y` and `|l| ≤ 2^-12·|y|` (log2's kernel),

    h1 = hi(h, 27),  rh = h1·c                       exact
    d  = l·LH + (h·cr + (h - h1)·c)

`rh + d` is within `(37·2^-69 + 2^-63 + 2^-65)·|y·log 2|` of `y·log 2` (`Mathri.Log10.lg_sumN`), and
`|d| ≤ 2^-12·|y|` (`lgHeadD_spec`); at `y = 0` both are zero (`lgHeadD_zero`). `log10_cr`
(`Mathri.Log10.F64.CR.NoFma`) and `log10_in` (`Mathri.Log10.F64.IN`) run it without FMA.
-/
module

public import Mathri.Log10.F64.Spec
public import Mathri.Log10.F64.NoFma.Err
import Mathri.Log10.Real
public import Mathri.Log2.F64.P0.NoFma.Kernel

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.Log2 Mathri.Sin Mathri.NoFma FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The head and the tail of the product by `log10 2` without FMA: `rh = h1·c` and
`d = l·LH + (h·cr + (h - h1)·c)`. -/
def lgHeadD (h l : Binary64) : Binary64 × Binary64 :=
  let h1 := hi h 27
  (h1 * d64 wLgHa, l * d64 wLgH + (h * d64 wLgHb + (h - h1) * d64 wLgHa))

set_option maxRecDepth 8000 in
/-- **The head at `y = 0`**: both parts zero. -/
theorem lgHeadD_zero {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (h0 : val h = 0)
    (l0 : val l = 0) :
    Fin64 (lgHeadD h l).1 ∧ val (lgHeadD h l).1 = 0 ∧ Fin64 (lgHeadD h l).2 ∧
      val (lgHeadD h l).2 = 0 := by
  obtain ⟨fH, -⟩ := lgw64_spec
  obtain ⟨fa, fb, -⟩ := lgSplit_spec
  unfold lgHeadD
  dsimp only
  obtain ⟨fh1, -, -, -, hh1⟩ := hi_spec fh (Or.inl h0) 27 ⟨by norm_num, by norm_num⟩
  rw [h0, abs_zero] at hh1
  have v10 : val (hi h 27) = 0 := abs_nonpos_iff.1 hh1
  obtain ⟨f1, v1⟩ := z_mul fh1 fa (by rw [v10, zero_mul])
  obtain ⟨f2, v2⟩ := z_mul fl fH (by rw [l0, zero_mul])
  obtain ⟨f3, v3⟩ := z_mul fh fb (by rw [h0, zero_mul])
  obtain ⟨f4, v4⟩ := z_sub fh fh1 (by rw [h0, v10, sub_zero])
  obtain ⟨f5, v5⟩ := z_mul f4 fa (by rw [v4, zero_mul])
  obtain ⟨f6, v6⟩ := z_add f3 f5 (by rw [v3, v5, add_zero])
  obtain ⟨f7, v7⟩ := z_add f2 f6 (by rw [v2, v6, add_zero])
  exact ⟨f1, v1, f7, v7⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The head and the tail** against `y·log10 2`, for `y ≠ 0`. -/
theorem lgHeadD_spec {h l : Binary64} {y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - y| ≤ 37 / 2 ^ 69 * |y|) (hl : |val l| ≤ 1 / 2 ^ 12 * |y|)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hy1 : |y| ≤ 1074) :
    Fin64 (lgHeadD h l).1 ∧ Fin64 (lgHeadD h l).2 ∧
      |val (lgHeadD h l).1 + val (lgHeadD h l).2 - y * Real.logb 10 2| ≤
        (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * |y * Real.logb 10 2| ∧
      |val (lgHeadD h l).2| ≤ 1 / 2 ^ 13 * |y| ∧ |val (lgHeadD h l).1| ≤ 2000 := by
  obtain ⟨fH, -, hL, hLL, hLH1, hLH2, -⟩ := lgw64_spec
  obtain ⟨fa, fb, hcM, hc1, hc2, hcr, hcrb⟩ := lgSplit_spec
  have hLH : |val (d64 wLgH)| ≤ 31 / 100 := by
    rw [abs_le]; constructor <;> linarith only [hLH1, hLH2]
  unfold lgHeadD
  dsimp only
  have hy0 := abs_nonneg y
  have hKY : 37 / 2 ^ 69 * |y| ≤ 1 / 2 ^ 50 * |y| := mul_le_mul_of_nonneg_right (by norm_num) hy0
  have hH1 : |val h| ≤ 1100 := by
    have h1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at h1
    have h2 := abs_sub (val l) y
    linarith only [h1, h2, hk, hl, hy1, hy0, hKY]
  have hH2 : |val h| ≤ 2 * |y| := by
    have h1 := abs_sub (val h + val l - y) (val l - y)
    rw [show val h + val l - y - (val l - y) = val h by ring] at h1
    have h2 := abs_sub (val l) y
    linarith only [h1, h2, hk, hl, hy0, hKY]
  have hH0 : 1 / 2 ^ 56 ≤ |val h| := by
    have h1 := abs_sub_abs_le_abs_sub y (val h)
    have h2 : |y - val h| ≤ |val h + val l - y| + |val l| := by
      have := abs_add_le (-(val h + val l - y)) (val l)
      rw [abs_neg, show -(val h + val l - y) + val l = y - val h by ring] at this; exact this
    linarith only [h1, h2, hk, hl, hy, hKY]
  have hlb : |val l| ≤ 17 := by linarith only [hl, hy1, hy0]
  -- `rh + e1 = h·c`, exact
  obtain ⟨frh, fe1, vre, brh, be1, -⟩ := lg_th fh fa (Or.inr (le_trans (by norm_num) hH0))
    (hH1.trans (by norm_num)) hcM (by norm_num) hc1 hc2
  -- `t`, `d`
  obtain ⟨fm, em, am⟩ := rn_mul fh fb hH1 (hcrb.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1))
    (by norm_num)
  obtain ⟨ft, et, at'⟩ := rn_add fm fe1 am (be1.trans (by
    have := mul_le_mul_of_nonneg_left hH1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    exact this.trans (by norm_num : (1 : ℝ) / 2 ^ 24 * 1100 ≤ 1))) (by norm_num)
  obtain ⟨fn, en, an⟩ := rn_mul fl fH hlb (hLH.trans (by norm_num : (31 : ℝ) / 100 ≤ 1))
    (by norm_num)
  obtain ⟨fd, ed, ad⟩ := rn_add fn ft an at' (by norm_num)
  have E := lg_sumN Mathri.Log10.lg2_gt (by norm_num) (by norm_num) (by norm_num) hk hl hL hLL hLH
    hcr hcrb vre be1 (weaken_η em) (weaken_η et) (weaken_η en) (weaken_η ed) hy
  -- `|d| ≤ 2^-13·|y|`
  have hd : |val (l * d64 wLgH + (h * d64 wLgHb + (h - hi h 27) * d64 wLgHa))| ≤
      1 / 2 ^ 13 * |y| := by
    have hu := u_eq
    have hη := η_le
    have pn : |val l * val (d64 wLgH)| ≤ 31 / 100 * (1 / 2 ^ 12 * |y|) := by
      rw [abs_mul]; exact mul_le_mul hl hLH (abs_nonneg _) (by positivity) |>.trans_eq (by ring)
    have pm' : |val h * val (d64 wLgHb)| ≤ 2 * |y| * (1 / 2 ^ 20) := by
      rw [abs_mul]; exact mul_le_mul hH2 hcrb (abs_nonneg _) (by positivity)
    have q1 := abs_le_of_sub (weaken_η en)
    have q2 := abs_le_of_sub (weaken_η em)
    have q3 := abs_le_of_sub (weaken_η et)
    have q4 := abs_le_of_sub (weaken_η ed)
    have r1 := abs_add_le (val (l * d64 wLgH)) (val (h * d64 wLgHb + (h - hi h 27) * d64 wLgHa))
    have r2 := abs_add_le (val (h * d64 wLgHb)) (val ((h - hi h 27) * d64 wLgHa))
    have be1' : |val ((h - hi h 27) * d64 wLgHa)| ≤ 1 / 2 ^ 24 * (2 * |y|) :=
      be1.trans (mul_le_mul_of_nonneg_left hH2 (by norm_num))
    have hη' : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 140 * |y| := by
      have := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 140)
      linarith only [this]
    linarith only [q1, q2, q3, q4, r1, r2, pn, pm', be1', hη', hy0,
      abs_nonneg (val (l * d64 wLgH)), abs_nonneg (val (h * d64 wLgHb)),
      abs_nonneg (val (h * d64 wLgHb + (h - hi h 27) * d64 wLgHa))]
  refine ⟨frh, fd, E, hd, ?_⟩
  have := mul_le_mul_of_nonneg_left hH1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith only [brh, this]

end Mathri.Log10
