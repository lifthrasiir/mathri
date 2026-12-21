/-
The tiny path of the binary64 `erfc_in`, `2^-55 ≤ |x| < 2^-30`: `1 - c1h·x` as the pair
`(H, L)` of
`erfc_cr` (`Mathri.Erfc.c64Tiny`), then the test and the step toward zero of `sin_in`
(`Mathri.Sin.zStep`, `e = 2^-75`). `H + L` is within `2^-79` of `erfc x`, which is within `2^-28`
of `1`, so the step gives a strict truncation of `erfc x`, or NaN when its test fails (`ctInZ_ok`).
No axiom.
-/
module

public import Mathri.Erfc.F64.CR.SmallZiv
public import Mathri.Sin.F64.IN.Near

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin (zStep zStep_ok)

set_option exponentiation.threshold 2000

/-- The word of `2^-75`, the width of the tiny path's test. -/
def wInT : Nat := 0x3b40000000000000

theorem wInT_spec : Fin64 (d64 wInT) ∧ val (d64 wInT) = 1 / 2 ^ 75 := by
  have := of_decodes (w := wInT) (q := 1 / 2 ^ 75) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The tiny path's step: a truncation of `erfc x`, or NaN. -/
noncomputable def ctInZ (x : Binary64) : Binary64 :=
  zStep (d64 wInT) (c64Tiny .nearest x).1 (c64Tiny .nearest x).2

set_option maxRecDepth 8000 in
/-- **The tiny path's step is a strict truncation of `erfc x`, or not finite**, for
`|x| ≤ 2^-30`. -/
theorem ctInZ_ok {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ (-30 : ℤ)) :
    ¬ Fin64 (ctInZ x) ∨ TruncOK (ctInZ x) (erfc (val x)) := by
  obtain ⟨fH, fL, hT, hH1, hH3, hL, hs⟩ := ct_pair .nearest fx hx
  obtain ⟨fE, vE⟩ := wInT_spec
  have hx1 : |val x| ≤ 1 / 2 ^ 30 := by
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num] at hx; exact hx
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hs0 : 1 / 2 ≤ |erfc (val x)| := by
    rw [abs_of_pos (by linarith only [s1, show (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 by norm_num])]
    linarith only [s1, show (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 by norm_num]
  have hs1 : |erfc (val x)| ≤ 2 := by
    rw [abs_of_pos (by linarith only [s1, show (1 : ℝ) / 2 ^ 28 ≤ 1 / 2 by norm_num])]
    linarith only [s2, show (1 : ℝ) / 2 ^ 28 ≤ 1 by norm_num]
  unfold ctInZ
  refine zStep_ok fH fL fE vE (by norm_num) (by norm_num) (K := 1 / 2 ^ 78) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · have h1 : |val x| / 2 ^ 50 ≤ 1 / 2 ^ 80 := by linarith only [hx1]
    have h2 : (1 : ℝ) / 2 ^ 78 * (1 / 2) ≤ 1 / 2 ^ 78 * |erfc (val x)| :=
      mul_le_mul_of_nonneg_left hs0 (by norm_num)
    linarith only [hT, h1, h2]
  · have : (1 : ℝ) / 2 ^ 10 * (1 / 2) ≤ 1 / 2 ^ 10 * |erfc (val x)| :=
      mul_le_mul_of_nonneg_left hs0 (by norm_num)
    linarith only [hL, this]
  · exact le_trans (by norm_num) hs0
  · exact hs1.trans (by norm_num)

end Mathri.Erfc
