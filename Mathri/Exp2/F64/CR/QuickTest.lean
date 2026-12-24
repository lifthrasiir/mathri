/-
The rounding test of the first stage of the correctly rounded binary64 exponentials: `y = RN(V)` is
returned when adding `(1 + c)·d` to it, `d` the rounded `V - y`, still rounds to `y`
(`resTest`). Then every `Y` within `ε·y` of `V` rounds to `y` too, when `ε·(1 + c) < c·2^-54`:

* either `c·|d|` is more than the error, and `Y` lies between `y - ε·y` and `y + (1 + c)·d` (or the
  mirror image), which both round to `y`;
* or `|d|` is small, and `Y` is closer than `2^-54·y` to `y`, the least half gap around `y`
  (`rn_near`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Two binary64 values closer than `2^-53` relatively to the larger are equal. -/
private theorem grid_sep {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (hb0 : 0 < b) (hab : b < a)
    (h : a - b < a / 2 ^ 53) : False := by
  have ha0 : 0 < a := hb0.trans hab
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow (y := (2 : ℝ)) hb0 (by norm_num)
  have hp := two_zpow_pos E
  obtain ⟨m, hm⟩ := exists_int_of_le ha E (by rw [abs_of_pos ha0]; exact hE1.trans hab.le)
  obtain ⟨n, hn⟩ := exists_int_of_le hb E (by rw [abs_of_pos hb0]; exact hE1)
  have hz : (2 : ℝ) ^ (E - 52) = 2 ^ E / 2 ^ 52 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [zpow_add₀ (by norm_num), zpow_one] at hE2
  rw [hz] at hm hn
  have hmn : n + 1 ≤ m := by
    by_contra hc
    have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ E / 2 ^ 52)
    linarith only [this, hm, hn, hab]
  have hmn' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
  have hd := mul_le_mul_of_nonneg_right hmn' (by positivity : (0 : ℝ) ≤ 2 ^ E / 2 ^ 52)
  rcases le_or_gt a (2 ^ E * 2) with hc | hc
  · linarith only [hd, hm, hn, hc, h]
  · -- `b < 2^(E+1) < a` are at least two units apart
    have hU : (0 : ℝ) < 2 ^ E / 2 ^ 52 := by positivity
    have hn' : n < 2 ^ 53 := by
      by_contra hcn
      have : (2 : ℝ) ^ 53 ≤ n := by exact_mod_cast not_lt.1 hcn
      have := mul_le_mul_of_nonneg_right this hU.le
      linarith only [this, hn, hE2]
    have hm' : 2 ^ 53 < m := by
      by_contra hcm
      have : (m : ℝ) ≤ 2 ^ 53 := by exact_mod_cast not_lt.1 hcm
      have := mul_le_mul_of_nonneg_right this hU.le
      linarith only [this, hm, hc]
    have h2 : (n : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : n + 2 ≤ m)
    have := mul_le_mul_of_nonneg_right h2 hU.le
    linarith only [this, hm, hn, hE2, h, hp]

/-- Closer than `2^-54·y` to a positive binary64 `y`, everything rounds to `y`. -/
theorem rn_near {y Y : ℝ} (hy : OnGrid y) (hy0 : 0 < y) (h : |Y - y| < y / 2 ^ 54) :
    Model.roundAt fmt Y = y := by
  have hn := round_nearest hy Y
  have hw := onGrid_roundAt Y
  set w := Model.roundAt fmt Y
  rw [abs_sub_comm y Y] at hn
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hwa : |w - y| < y / 2 ^ 53 := by
    have := abs_sub_le w Y y
    linarith only [this, hn, h]
  obtain ⟨a1, a2⟩ := abs_lt.1 hwa
  rcases lt_trichotomy w y with hc | hc | hc
  · exact (grid_sep hy hw (by linarith only [a1, hy0]) hc (by linarith only [a1])).elim
  · exact hc
  · exact (grid_sep hw hy hy0 hc (by linarith only [a2, hc])).elim

/-- **The rounding test.** -/
theorem resTest {y V Y d c ε : ℝ} (hy : OnGrid y) (hy1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ y)
    (hc1 : 1 / 2 ^ 8 ≤ c) (hc2 : c ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    (hV : |V - Y| ≤ ε * y) (hd : |d - (V - y)| ≤ u * |V - y| + η)
    (ht : Model.roundAt fmt (y + (1 + c) * d) = y) :
    Model.roundAt fmt Y = y := by
  have hy0 : 0 < y := (two_zpow_pos _).trans_le hy1
  have hη : η ≤ y / 2 ^ 75 := by
    have : η = 2 ^ (-1000 : ℤ) / 2 ^ 75 := by unfold η; norm_num
    rw [this]; exact div_le_div_of_nonneg_right hy1 (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  rw [hu] at hd
  set D := V - y with hD
  have hV' : |Y - y - D| ≤ ε * y := by
    rw [show Y - y - D = -(V - Y) by rw [hD]; ring, abs_neg]; exact hV
  obtain ⟨v1, v2⟩ := abs_le.1 hV'
  -- `ε < 2^-54`
  have hε1 : ε ≤ (1 - 1 / 1000) / 2 ^ 54 := by
    have h0 : 0 < c := lt_of_lt_of_le (by norm_num) hc1
    by_contra hh
    rw [not_le] at hh
    have h1 := mul_lt_mul_of_pos_left hh h0
    linarith only [h1, hε, hε0]
  have hεy : ε * y ≤ (1 - 1 / 1000) / 2 ^ 54 * y := mul_le_mul_of_nonneg_right hε1 hy0.le
  have hεy0 : 0 ≤ ε * y := mul_nonneg hε0 hy0.le
  have hDd : |D| * (1 - 1 / 2 ^ 53) ≤ |d| + y / 2 ^ 75 := by
    have h1 := abs_sub_abs_le_abs_sub D d
    rw [abs_sub_comm D d] at h1
    linarith only [h1, hd, hη]
  have hD0 := abs_nonneg D
  -- the error against `c·|d|`
  rcases le_or_gt (ε * y + |D| / 2 ^ 53 + y / 2 ^ 75) (c * |d|) with hbig | hsmall
  · have hlow : Model.roundAt fmt (y - ε * y) = y := rn_near hy hy0 (by
      rw [show y - ε * y - y = -(ε * y) by ring, abs_neg, abs_of_nonneg hεy0]
      linarith only [hεy, hy0])
    have hupp : Model.roundAt fmt (y + ε * y) = y := rn_near hy hy0 (by
      rw [show y + ε * y - y = ε * y by ring, abs_of_nonneg hεy0]
      linarith only [hεy, hy0])
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    rcases le_or_gt 0 d with hs | hs
    · rw [abs_of_nonneg hs] at hbig
      have a1 : Y ≤ y + (1 + c) * d := by linarith only [v2, d1, hη, hbig]
      -- `D` may be negative only by a rounding of `0`, which `hbig` excludes
      have hDn : 0 ≤ D := by
        by_contra hneg
        rw [not_le] at hneg
        rw [abs_of_neg hneg] at d2 hbig
        have hcd : c * d ≤ d := by nlinarith only [hc2, hs]
        linarith only [d2, hbig, hcd, hη, hεy0, hneg]
      have a2 : y - ε * y ≤ Y := by linarith only [v1, hDn]
      exact le_antisymm (ht ▸ Model.roundAt_mono fmt a1) (hlow ▸ Model.roundAt_mono fmt a2)
    · rw [abs_of_neg hs] at hbig
      have a1 : y + (1 + c) * d ≤ Y := by linarith only [v1, d2, hη, hbig]
      have hDn : D ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        rw [abs_of_pos hpos] at d1 hbig
        have hcd : c * -d ≤ -d := by nlinarith only [hc2, hs]
        linarith only [d1, hbig, hcd, hη, hεy0, hpos]
      have a2 : Y ≤ y + ε * y := by linarith only [v2, hDn]
      exact le_antisymm (hupp ▸ Model.roundAt_mono fmt a2) (ht ▸ Model.roundAt_mono fmt a1)
  · -- `|d|` is small
    have h0 : 0 < c := lt_of_lt_of_le (by norm_num) hc1
    refine rn_near hy hy0 ?_
    have hYy : |Y - y| ≤ ε * y + |D| := by
      have := abs_add_le (Y - y - D) D
      rw [sub_add_cancel] at this
      linarith only [this, hV']
    refine lt_of_le_of_lt hYy ?_
    -- `c·(ε·y + |D|) ≤ ε·(1 + c)·y + …`
    have k1 : c * (|D| * (1 - 1 / 2 ^ 53)) ≤ c * (|d| + y / 2 ^ 75) :=
      mul_le_mul_of_nonneg_left hDd h0.le
    have k2 : ε * (1 + c) * y ≤ c * ((1 - 1 / 1000) / 2 ^ 54) * y :=
      mul_le_mul_of_nonneg_right hε hy0.le
    have k3 : c * (y / 2 ^ 75) ≤ y / 2 ^ 75 := by
      have := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ y / 2 ^ 75)
      linarith only [this]
    have k4 : 1 / 2 ^ 8 * |D| ≤ c * |D| := mul_le_mul_of_nonneg_right hc1 hD0
    have k5 : 1 / 2 ^ 8 * y ≤ c * y := mul_le_mul_of_nonneg_right hc1 hy0.le
    have k6 : c * |D| * (1 - 1 / 2 ^ 32) ≤ ε * y + 2 * (y / 2 ^ 75) := by
      linarith only [k1, k3, k4, hsmall, hD0]
    have k7 : c * (ε * y + |D|) < c * (y / 2 ^ 54) := by
      have hcD : 0 ≤ c * |D| := mul_nonneg h0.le hD0
      have k8 : c * |D| ≤ (ε * y + 2 * (y / 2 ^ 75)) * (1 + 1 / 2 ^ 31) := by
        have := mul_le_mul_of_nonneg_right k6 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 31)
        linarith only [this, hcD]
      have k9 : ε * y ≤ c * ((1 - 1 / 1000) / 2 ^ 54) * y := by
        have := mul_nonneg h0.le hεy0
        linarith only [k2, this]
      linarith only [k2, k8, k9, k5, hy0]
    exact lt_of_mul_lt_mul_left k7 h0.le

end Mathri.Exp2
