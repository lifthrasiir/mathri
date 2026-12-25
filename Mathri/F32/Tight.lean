/-
Two sharper facts of rounding to nearest in binary32, for programs promised within two units:

* `rn_tight`: in the normal range `|RN(z) - z| ≤ u/(1 + u)·|z|`; the slack against `u·|z|` takes an
  underflow elsewhere;
* `rn_two`: a real within one unit of `s` rounds to within two units of `s`, also across a power of two.
-/
module

public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The relative error in the normal range.** -/
theorem rn_tight {z : ℝ} (hz : (2 : ℝ) ^ (-125 : ℤ) ≤ |z|) :
    |Model.roundAt fmt z - z| ≤ 1 / (2 ^ 24 + 1) * |z| := by
  have h0 : z ≠ 0 := by
    rintro rfl; rw [abs_zero] at hz; exact absurd hz (not_le.2 (two_zpow_pos _))
  obtain ⟨E, h1, h2⟩ := exists_binade h0
  have hE : -125 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hz.trans_lt h2)
    omega
  obtain ⟨n1, -⟩ := round_near z E hE h1 h2
  have hp := two_zpow_pos (E - 24)
  have e1 : (2 : ℝ) ^ E = 2 ^ 24 * 2 ^ (E - 24) := by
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

/-- **Within one unit, rounded, within two.** -/
theorem rn_two {z s : ℝ} (h : |z - s| ≤ ulp s) : |Model.roundAt fmt z - s| ≤ 2 * ulp s := by
  obtain ⟨c, hc, hu, hs, -⟩ := ulp_spec s
  rw [hu] at h ⊢
  have hg := two_zpow_pos c
  have hP : (2 : ℝ) ^ (c + 24) = 2 ^ 24 * 2 ^ c := by
    rw [add_comm, zpow_add₀ (by norm_num)]; norm_cast
  rw [hP] at hs
  set g : ℝ := 2 ^ c with hgdef
  set n := ⌊s / g⌋
  have h0 : (n : ℝ) * g ≤ s := by rw [← le_div_iff₀ hg]; exact Int.floor_le _
  have h1 : s < ((n + 1 : ℤ) : ℝ) * g := by
    rw [← div_lt_iff₀ hg]; push_cast; exact Int.lt_floor_add_one _
  obtain ⟨s1, s2⟩ := abs_lt.1 hs
  have b1 : -(2 ^ 24 : ℤ) ≤ n := by
    have : ((-(2 ^ 24) : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hg.le
      push_cast at h1 ⊢; linarith only [s1, h1]
    have := Int.cast_lt.1 this
    omega
  have b2 : n < 2 ^ 24 := by
    have : (n : ℝ) < ((2 ^ 24 : ℤ) : ℝ) := by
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
    constructor <;> linarith only [this.1, this.2, a1, a2, h0, h1, hg]
  rcases le_total z ((n + 1) * g) with k' | k'
  · replace r0 := r0.trans (le_of_eq (abs_of_nonpos (by linarith only [k])))
    replace r1 := r1.trans (le_of_eq (abs_of_nonneg (by linarith only [k'])))
    have t0 := abs_le.1 r0
    have t1 := abs_le.1 r1
    constructor <;> linarith only [t0.1, t1.2, h0, h1, hg]
  · replace r1 := r1.trans (le_of_eq (abs_of_nonpos (by linarith only [k'])))
    have := abs_le.1 r1
    constructor <;> linarith only [this.1, this.2, a1, a2, h0, h1, hg]

end Mathri.F32
