/-
The last rounding of a binary32 program computed in binary64, against a looser kernel than
`Mathri.F32.NearLast.faithful` needs: a kernel within `c·|F|` of `F`, rounded at least as close as
`RN` (`Mathri.F32.NearLast`), is within `(1/2 + 2^25·c)·ulp F` of `F` (`NearLast.close`), so within
`2^p` ulp when `1/2 + 2^25·c ≤ 2^p`.

`close_of_le`: a real `z` within `D` of `s` rounds to within `ulp s / 2 + 2·D` of `s`, by any `w` at
least as close to `z` as rounding to nearest: the grid point nearest `s` is within `ulp s / 2` of
it, and `w` is no farther from `z` than that point.
-/
module

public import Mathri.F32.LastRnd
import Mathri.F32.EFT
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A real within `D` of `s` rounds to within `ulp s / 2 + 2·D` of `s`. -/
theorem close_of_le {z s w D : ℝ} (hw : |w - z| ≤ |Model.roundAt fmt z - z|) (h : |z - s| ≤ D) :
    |w - s| ≤ ulp s / 2 + 2 * D := by
  obtain ⟨c, hc, hu, hs, -⟩ := ulp_spec s
  rw [hu]
  have hg := two_zpow_pos c
  set g : ℝ := 2 ^ c with hgdef
  set n0 := ⌊s / g⌋
  have hf0 : (n0 : ℝ) ≤ s / g := Int.floor_le _
  have hf1 : s / g < n0 + 1 := Int.lt_floor_add_one _
  have hsg : |s / g| < 2 ^ 24 := by
    rw [abs_div, abs_of_pos hg, div_lt_iff₀ hg]
    rw [hgdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hs using 2; push_cast; ring
  have hsg' := abs_lt.1 hsg
  have hb0 : |n0| ≤ 2 ^ 24 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 24 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 24 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 24 := by linarith
      have : n0 < (2 ^ 24 : ℤ) := by exact_mod_cast this
      omega
  have hb1 : |n0 + 1| ≤ 2 ^ 24 := by
    rw [abs_le]; constructor
    · have : (-2 ^ 24 : ℝ) < n0 + 1 := by linarith
      have : (-2 ^ 24 : ℤ) < n0 + 1 := by exact_mod_cast this
      omega
    · have : (n0 : ℝ) < 2 ^ 24 := by linarith
      have : n0 < (2 ^ 24 : ℤ) := by exact_mod_cast this
      omega
  have ga := onGrid_of_int_le n0 c hb0 (by omega)
  have gb := onGrid_of_int_le (n0 + 1) c hb1 (by omega)
  set a : ℝ := n0 * g
  have ha : a ≤ s := by
    have := mul_le_mul_of_nonneg_right hf0 hg.le; rwa [div_mul_cancel₀ _ hg.ne'] at this
  have hb : s ≤ a + g := by
    have := mul_le_mul_of_nonneg_right hf1.le hg.le
    rw [div_mul_cancel₀ _ hg.ne'] at this; linarith
  -- the grid point `p` nearest `s`
  obtain ⟨p, gp, hp⟩ : ∃ p : ℝ, OnGrid p ∧ |p - s| ≤ g / 2 := by
    rcases le_total (s - a) (g / 2) with hl | hl
    · exact ⟨a, ga, by rw [abs_le]; constructor <;> linarith⟩
    · refine ⟨((n0 + 1 : ℤ) : ℝ) * 2 ^ c, gb, ?_⟩
      push_cast
      rw [add_mul, one_mul, abs_le]; constructor <;> linarith
  have d := hw.trans (round_nearest gp z)
  have e1 := abs_sub_le w z s
  have e2 := abs_sub_le p s z
  rw [abs_sub_comm s z] at e2
  linarith only [d, e1, e2, hp, h]

/-- **The last rounding of a looser kernel**: `K` within `c·|F|` of `F`, rounded by `R`, is within
`2^p` ulp of `F` when `1/2 + 2^25·c ≤ 2^p`. -/
theorem NearLast.close {R : Binary64 → Binary32} (hR : NearLast R) {K : Binary64} {F c : ℝ}
    {p : ℤ} (hK : F64.Fin64 K) (hr : |F64.val K| ≤ 16777215 * 2 ^ (104 : ℤ))
    (hb : |F64.val K - F| ≤ c * |F|) (hc0 : 0 ≤ c) (hp : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ p) :
    Fin32 (R K) ∧ |val (R K) - F| ≤ 2 ^ p * ulp F := by
  obtain ⟨f, hw⟩ := hR hK (by rw [posMax_eq]; exact hr)
  refine ⟨f, (close_of_le hw hb).trans ?_⟩
  have hu := ulp_ge F
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have hu0 : 0 ≤ ulp F := le_trans (by positivity) hu
  have k : 2 * (c * |F|) ≤ 2 ^ 25 * c * ulp F := by
    have := mul_le_mul_of_nonneg_left hu hc0
    nlinarith only [this]
  have k2 : (1 / 2 + 2 ^ 25 * c) * ulp F ≤ 2 ^ p * ulp F := mul_le_mul_of_nonneg_right hp hu0
  nlinarith only [k, k2]

end Mathri.F32
