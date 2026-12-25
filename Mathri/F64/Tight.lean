/-
Sharper facts of rounding to nearest in binary64, for programs promised within two units:

* `rn_tight`: in the normal range `|RN(z) - z| ≤ u/(1 + u)·|z|`; the slack against `u·|z|` takes an
  underflow elsewhere;
* `rn_half`: the absolute error `2^(e-54)` of `|z| ≤ 2^e`;
* `rn_two`: a real within one unit of `s` rounds to within two units of `s`, also across a power of two;
  `rn_one`: one within half a unit, to within one.
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The relative error in the normal range.** -/
theorem rn_tight {z : ℝ} (hz : (2 : ℝ) ^ (-1021 : ℤ) ≤ |z|) :
    |Model.roundAt fmt z - z| ≤ 1 / (2 ^ 53 + 1) * |z| := by
  have h0 : z ≠ 0 := by
    rintro rfl; rw [abs_zero] at hz; exact absurd hz (not_le.2 (two_zpow_pos _))
  obtain ⟨E, h1, h2⟩ := exists_binade h0
  have hE : -1021 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hz.trans_lt h2)
    omega
  obtain ⟨n1, -⟩ := round_near z E hE h1 h2
  have hp := two_zpow_pos (E - 53)
  have e1 : (2 : ℝ) ^ E = 2 ^ 53 * 2 ^ (E - 53) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have gE : OnGrid ((2 : ℝ) ^ E) := ⟨1, E, by norm_num, by norm_num, by omega⟩
  -- the distance to `±2^E`
  have n2 : |Model.roundAt fmt z - z| ≤ |z| - 2 ^ E := by
    rcases le_total 0 z with h | h
    · refine (round_nearest gE z).trans (le_of_eq ?_)
      rw [abs_of_nonneg h] at h1 ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [h1])]
    · refine (round_nearest (onGrid_neg gE) z).trans (le_of_eq ?_)
      rw [abs_of_nonpos h] at h1 ⊢
      rw [abs_of_nonneg (by linarith only [h1])]; ring
  rw [e1] at n2
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num)]
  generalize |Model.roundAt fmt z - z| = d at *
  linarith only [n1, n2, hp]

/-- Rounding below `2^e`. -/
theorem rn_half {z : ℝ} (e : ℤ) (he : -1021 ≤ e) (hz : |z| ≤ 2 ^ e) :
    |Model.roundAt fmt z - z| ≤ 2 ^ (e - 54) := by
  have hg := two_zpow_pos (e - 53)
  have e1 : (2 : ℝ) ^ e = 2 ^ 53 * 2 ^ (e - 53) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ (e - 54) = 1 / 2 * 2 ^ (e - 53) := by
    rw [show e - 54 = e - 53 - 1 by ring, zpow_sub_one₀ (by norm_num)]; ring
  have hq : |z / 2 ^ (e - 53)| ≤ 2 ^ 53 := by
    rw [abs_div, abs_of_pos hg, div_le_iff₀ hg, ← e1]; exact hz
  have hr := abs_sub_round (z / 2 ^ (e - 53))
  set n := round (z / 2 ^ (e - 53))
  have hn : |n| ≤ 2 ^ 53 := by
    have a := abs_le.1 hq
    have b := abs_le.1 hr
    have c1 : (n : ℝ) < ((2 ^ 53 + 1 : ℤ) : ℝ) := by push_cast; linarith only [a.2, b.1]
    have c2 : ((-2 ^ 53 - 1 : ℤ) : ℝ) < n := by push_cast; linarith only [a.1, b.2]
    have d1 := Int.cast_lt.1 c1
    have d2 := Int.cast_lt.1 c2
    rw [abs_le]; constructor <;> omega
  refine (round_nearest (onGrid_of_int_le n (e - 53) hn (by omega)) z).trans ?_
  rw [e2, abs_sub_comm]
  have : z - n * 2 ^ (e - 53) = (z / 2 ^ (e - 53) - n) * 2 ^ (e - 53) := by field_simp
  rw [this, abs_mul, abs_of_pos hg]
  exact mul_le_mul_of_nonneg_right hr hg.le

/-- **Rounding at most doubles a distance of half a unit or more.** -/
theorem rn_twice {z s e : ℝ} (h : |z - s| ≤ e) (he : ulp s ≤ 2 * e) :
    |Model.roundAt fmt z - s| ≤ 2 * e := by
  obtain ⟨c, hc, hu, hs, -⟩ := ulp_spec s
  rw [hu] at he
  have hg := two_zpow_pos c
  have hP : (2 : ℝ) ^ (c + 53) = 2 ^ 53 * 2 ^ c := by
    rw [add_comm, zpow_add₀ (by norm_num)]; norm_cast
  rw [hP] at hs
  set g : ℝ := 2 ^ c with hgdef
  set n := ⌊s / g⌋
  have h0 : (n : ℝ) * g ≤ s := by rw [← le_div_iff₀ hg]; exact Int.floor_le _
  have h1 : s < ((n + 1 : ℤ) : ℝ) * g := by
    rw [← div_lt_iff₀ hg]; push_cast; exact Int.lt_floor_add_one _
  obtain ⟨s1, s2⟩ := abs_lt.1 hs
  have b1 : -(2 ^ 53 : ℤ) ≤ n := by
    have : ((-(2 ^ 53) : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hg.le
      push_cast at h1 ⊢; linarith only [s1, h1]
    have := Int.cast_lt.1 this
    omega
  have b2 : n < 2 ^ 53 := by
    have : (n : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hg.le
      push_cast; linarith only [s2, h0]
    exact Int.cast_lt.1 this
  have r0 := round_nearest (onGrid_of_int_le n c (by rw [abs_le]; omega) hc) z
  have r1 := round_nearest (onGrid_of_int_le (n + 1) c (by rw [abs_le]; omega) hc) z
  rw [← hgdef] at r0 r1
  push_cast at h1 r1
  obtain ⟨a1, a2⟩ := abs_le.1 h
  rw [abs_le]
  rcases le_total z (n * g) with k | k
  · replace r0 := r0.trans (le_of_eq (abs_of_nonneg (by linarith only [k])))
    have := abs_le.1 r0
    constructor <;> linarith only [this.1, this.2, a1, a2, h0, h1, hg, he]
  rcases le_total z ((n + 1) * g) with k' | k'
  · replace r0 := r0.trans (le_of_eq (abs_of_nonpos (by linarith only [k])))
    replace r1 := r1.trans (le_of_eq (abs_of_nonneg (by linarith only [k'])))
    have t0 := abs_le.1 r0
    have t1 := abs_le.1 r1
    constructor <;> linarith only [t0.1, t1.2, h0, h1, hg, he]
  · replace r1 := r1.trans (le_of_eq (abs_of_nonpos (by linarith only [k'])))
    have := abs_le.1 r1
    constructor <;> linarith only [this.1, this.2, a1, a2, h0, h1, hg, he]

/-- **Within one unit, rounded, within two.** -/
theorem rn_two {z s : ℝ} (h : |z - s| ≤ ulp s) : |Model.roundAt fmt z - s| ≤ 2 * ulp s :=
  rn_twice h (by linarith only [(abs_nonneg _).trans h])

/-- **Within half a unit, rounded, within one.** -/
theorem rn_one {z s : ℝ} (h : |z - s| ≤ ulp s / 2) : |Model.roundAt fmt z - s| ≤ ulp s :=
  (rn_twice h (by linarith only)).trans (by linarith only)

end Mathri.F64
