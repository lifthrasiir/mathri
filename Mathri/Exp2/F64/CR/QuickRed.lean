/-
The reduction of the first stage of the correctly rounded binary64 `exp2` (`Mathri.Exp2.quickTQ`):
for a finite binary64 `x` with `|x| < 1012`,

    s = x + SH  is  SH + n/512  with  |x - n/512| ≤ 2^-10  (`SH = 1.5·2^43`, round to nearest)
    r = x - (s - SH)  is exactly  x - n/512

and the word of `s` holds `n` in its low bits (`quickRed`). `Mathri.Exp2.any_red` is the same
reduction in every rounding mode, where `|r| ≤ 2^-9` and `r` is rounded.
-/
module

public import Mathri.Exp2.F64.AnyMode.Fn
import Mathri.Exp2.F64.AnyMode.Red
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `x - n/512` is a binary64 value when it is at most `2^-10` (then `x` is a multiple of `2^-62`
unless `n = 0`). -/
private theorem quickRed_onGrid {X : ℝ} (hX : OnGrid X) (n : ℤ) (hnX : |X - n / 512| ≤ 1 / 1024) :
    OnGrid (X - n / 512) := by
  by_cases hn0 : n = 0
  · rw [hn0]; simp only [Int.cast_zero, zero_div, sub_zero]; exact hX
  obtain ⟨m, e, hXm, hm, he⟩ := hX
  have hXa : 1 / 1024 ≤ |X| := by
    have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h1 := abs_sub_abs_le_abs_sub (n / 512 : ℝ) X
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512), abs_sub_comm] at h1
    linarith only [h1, hn1', hnX]
  have he62 : -62 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : |X| < 2 ^ 53 * 2 ^ e := by
      rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [← Int.cast_abs]; exact_mod_cast hm
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-63 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-63 : ℤ) = 1 / 1024 := by norm_num
    have h3 : (2 : ℝ) ^ 53 * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-63 : ℤ) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    exact absurd (lt_of_lt_of_le h1 (h3.trans h4.le)) (not_lt.2 hXa)
  set N : ℤ := m * 2 ^ (e + 62).toNat - n * 2 ^ 53 with hN
  have hXN : X - n / 512 = N * 2 ^ (-62 : ℤ) := by
    have hz : (2 : ℝ) ^ e = 2 ^ ((e + 62).toNat : ℕ) * 2 ^ (-62 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hXm, hz, hN]; push_cast
    rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]; ring
  refine ⟨N, -62, hXN, ?_, by norm_num⟩
  have hNr : |(N : ℝ)| ≤ 2 ^ 52 := by
    have h1 : |(N : ℝ)| * 2 ^ (-62 : ℤ) ≤ 1 / 1024 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-62 : ℤ)), ← abs_mul, ← hXN]
      exact hnX
    rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num] at h1
    norm_num at h1 ⊢; linarith only [h1]
  have : |N| ≤ 2 ^ 52 := by
    have h := hNr; rw [← Int.cast_abs] at h; exact_mod_cast h
  omega

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem quickRed {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    ∃ n : ℤ, -518144 ≤ n ∧ n ≤ 518144 ∧
      Fin64 (x - (x + d64 wSH43 - d64 wSH43)) ∧
      val (x - (x + d64 wSH43 - d64 wSH43)) = val x - n / 512 ∧
      |val x - n / 512| ≤ 1 / 1024 ∧
      (ExecFloat.Binary.toNatBits (x + d64 wSH43) : ℤ) % 4503599627370496 =
        2251799813685248 + n := by
  set X := val x with hXd
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hxa
  obtain ⟨hSf, hSv⟩ := wSH43_spec
  set SH : ℝ := 13194139533312 with hSHd
  -- s
  have hsf : Fin64 (x + d64 wSH43) := add_fin hx hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ X + SH := by rw [hSHd]; linarith only [hX1]
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith only [hX2])
  have hsv : val (x + d64 wSH43) = Model.roundAt fmt (X + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest multiple of 1/512
  set n0 : ℤ := ⌊512 * X + 1 / 2⌋ with hn0
  have hn0a : (n0 : ℝ) ≤ 512 * X + 1 / 2 := Int.floor_le _
  have hn0b : 512 * X + 1 / 2 < n0 + 1 := Int.lt_floor_add_one _
  have hn0lo : -518145 < n0 := by
    have : (-518145 : ℝ) < n0 := by linarith only [hn0b, hX1]
    exact_mod_cast this
  have hn0hi : n0 < 518145 := by
    have : (n0 : ℝ) < 518145 := by linarith only [hn0a, hX2]
    exact_mod_cast this
  have h9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 := by norm_num
  have hg : OnGrid (SH + n0 / 512) := by
    refine ⟨6755399441055744 + n0, -9, ?_, ?_, by norm_num⟩
    · rw [hSHd, h9]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (X + SH)
  have hgz : |SH + n0 / 512 - (X + SH)| ≤ 1 / 1024 := by
    rw [show SH + n0 / 512 - (X + SH) = n0 / 512 - X by ring, abs_le]
    constructor <;> linarith only [hn0a, hn0b]
  rw [← hsv] at hnear
  have hs1 : |val (x + d64 wSH43) - (X + SH)| ≤ 1 / 1024 := hnear.trans hgz
  -- `s` is a multiple of `1/512`
  have hsbig : (2 : ℝ) ^ (43 : ℤ) ≤ |val (x + d64 wSH43)| := by
    have h1 := (abs_le.1 hs1).1
    have h43 : (2 : ℝ) ^ (43 : ℤ) = 8796093022208 := by norm_num
    rw [h43, abs_of_nonneg (by rw [hSHd] at h1; linarith only [h1, hX1])]
    rw [hSHd] at h1; linarith only [h1, hX1]
  obtain ⟨m, hm⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (X + SH)) 43 hsbig
  rw [show (43 : ℤ) - 52 = -9 by norm_num] at hm
  set n : ℤ := m - 6755399441055744 with hnd
  have hsn : val (x + d64 wSH43) = SH + n / 512 := by
    rw [hm, h9, hnd, hSHd]; push_cast; ring
  have hnX : |X - n / 512| ≤ 1 / 1024 := by
    rw [hsn, show SH + n / 512 - (X + SH) = -(X - n / 512) by ring, abs_neg] at hs1
    exact hs1
  have hn1 : -518144 ≤ n := by
    have : (-518145 : ℝ) < n := by have := (abs_le.1 hnX).2; linarith only [this, hX1]
    have : (-518145 : ℤ) < n := by exact_mod_cast this
    omega
  have hn2 : n ≤ 518144 := by
    have : (n : ℝ) < 518145 := by have := (abs_le.1 hnX).1; linarith only [this, hX2]
    have : n < (518145 : ℤ) := by exact_mod_cast this
    omega
  -- s - SH = n/512, exactly
  have hng : OnGrid ((n : ℝ) / 512) :=
    ⟨n, -9, by rw [h9]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hn1r : (-518144 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2r : (n : ℝ) ≤ 518144 := by exact_mod_cast hn2
  have hndf : Fin64 (x + d64 wSH43 - d64 wSH43) := sub_fin hsf hSf (by
    rw [hsn, hSv, show SH + n / 512 - SH = (n : ℝ) / 512 by rw [hSHd]; ring]
    have hb : (1013 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
      le_trans (by norm_num : (1013 : ℝ) ≤ 2 ^ (10 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [abs_le]
    constructor <;> linarith only [hn1r, hn2r, hb])
  have hndv : val (x + d64 wSH43 - d64 wSH43) = n / 512 := by
    have : val (x + d64 wSH43) - val (d64 wSH43) = n / 512 := by rw [hsn, hSv, hSHd]; ring
    rw [sub_exact hndf (by rw [this]; exact hng), this]
  -- r = x - (s - SH), exactly
  have hrg : OnGrid (X - n / 512) := quickRed_onGrid (onGrid_val hx) n hnX
  have hrf : Fin64 (x - (x + d64 wSH43 - d64 wSH43)) := sub_fin hx hndf (by
    rw [hndv]
    refine hnX.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrv : val (x - (x + d64 wSH43 - d64 wSH43)) = X - n / 512 := by
    rw [sub_exact hrf (by rw [hndv]; exact hrg), hndv]
  -- the low bits of s
  have hbits := toNatBits_mod_normal (x + d64 wSH43) hsf (6755399441055744 + n) (-9)
    (by rw [hsn, h9, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  refine ⟨n, hn1, hn2, hrf, hrv, hnX, ?_⟩
  rw [hbits]; ring

end Mathri.Exp2
