/-
The binary32 `acos` outside the regions of `Mathri.Atan.F32.CR.AcosCert`.

* `goodC_one`, `goodC_neg_one`: `arccos 1 = 0` and `arccos (-1) = π`.
* `goodC_small`: for `|x| ≤ 2^-26`, `arccos x = π/2 - arcsin x` and `π/2` lie in one rounding cell,
  away from its midpoints by more than `2^-26 + b`.
* `goodC_strip`: for `2^-26 ≤ x < 2^-25`, the only midpoint near `arccos x` is
  `μ = 26353589·2^-24`, `π/2 - μ ≈ 1.589·10^-8`; the words up to `0x328885a1` and from
  `0x328885a5` keep `arccos x` farther than `b` from it (the three between are listed).
-/
module

public import Mathri.Atan.F32.CR.TMDAcosCell
public import Mathri.Atan.F32.CR.TMDSmall
public import Mathri.Atan.F32.CR.TMDProof

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem goodC_one : GoodC 1 := by
  unfold GoodC atanfB; rw [arccos_one]; simp

private theorem ulpE_zero : (2 : ℝ) ^ ulpE 0 = 1 / 2 ^ 23 := by
  rw [show ulpE 0 = -23 by unfold ulpE; norm_num]; norm_num

private theorem ulpE_one : (2 : ℝ) ^ ulpE 1 = 1 / 2 ^ 22 := by
  rw [show ulpE 1 = -22 by unfold ulpE; norm_num]; norm_num

/-- **`x = -1`**: `arccos (-1) = π` lies within `2^-23·0.74` of `13176795·2^-22`. -/
theorem goodC_neg_one : GoodC (-1) := by
  unfold GoodC atanfB
  rw [arccos_neg_one]
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hp : 0 < π := by linarith only [h1]
  rw [abs_of_pos hp]
  refine good_of_near (KB := 1) (by norm_num) (by norm_num; linarith only [h1])
    (by norm_num; linarith only [h2]) (by positivity) (by linarith only [hp]) (N := 13176795) ?_
  intro z hz
  rw [ulpE_one, abs_lt]
  rcases hz with rfl | rfl <;> constructor <;> norm_num <;> linarith only [h1, h2]

/-- `|arcsin v| ≤ |v| + |v|³/4` for `|v| ≤ 2^-12`. -/
private theorem abs_arcsin_le {v : ℝ} (h : |v| ≤ 1 / 2 ^ 12) : |arcsin v| ≤ |v| + |v| ^ 3 / 4 := by
  rcases le_or_gt 0 v with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    obtain ⟨a1, a2⟩ := arcsin_near h0 h
    rw [abs_of_nonneg (h0.trans a1)]; exact a2
  · rw [abs_of_neg h0] at h ⊢
    obtain ⟨a1, a2⟩ := arcsin_near (neg_nonneg.2 h0.le) h
    rw [arcsin_neg] at a1 a2
    rw [abs_of_nonpos (by linarith only [a1, h0])]; linarith only [a2]

/-- **`|x| ≤ 2^-26`**: `arccos x ± b` round to `13176795·2^-23`. -/
theorem goodC_small {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 26) : GoodC x := by
  have ha := abs_arcsin_le (hx.trans (by norm_num))
  have hx3 : |x| ^ 3 / 4 ≤ 1 / 2 ^ 80 := by
    have : |x| ^ 3 ≤ (1 / 2 ^ 26) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
    norm_num at this ⊢; linarith only [this]
  have hs := abs_le.1 (ha.trans (add_le_add hx hx3))
  unfold GoodC atanfB
  rw [arccos_eq_pi_div_two_sub_arcsin]
  set F := π / 2 - arcsin x with hF
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hF1 : 1 ≤ F := by linarith only [hs.2, h1, hF]
  have hF0 : 0 < F := by linarith only [hF1]
  have hF2 : F < 2 := by linarith only [hs.1, h2, hF]
  rw [abs_of_pos hF0]
  refine good_of_near (KB := 0) (by norm_num) (by norm_num; exact hF1) (by norm_num; exact hF2)
    (by positivity) (by linarith only [hF0]) (N := 13176795) ?_
  intro z hz
  rw [ulpE_zero, abs_lt]
  rcases hz with rfl | rfl <;> constructor <;> norm_num <;>
    linarith only [h1, h2, hs.1, hs.2, hF, hF2, hF0]

/-- **`2^-26 ≤ x < 2^-25`, unlisted**: `arccos x ± b` round alike, on one side of
`μ = 26353589·2^-24`. -/
theorem goodC_strip (x : Binary32) (hx : Fin32 x) (hw1 : 0x32800000 ≤ ExecFloat.Binary.toNatBits x)
    (hw2 : ExecFloat.Binary.toNatBits x < 0x33000000)
    (hne : ExecFloat.Binary.toNatBits x ≤ 0x328885a1 ∨ 0x328885a5 ≤ ExecFloat.Binary.toNatBits x) :
    GoodC (val x) := by
  have hlo := val_ge_word hx (c := 0x32800000) (by norm_num) hw1 (by omega)
  have hhi := val_le_word hx (c := 0x32ffffff) (by norm_num) (by omega) (by omega)
  have e0 : wordAbs32 0x32800000 = 1 / 2 ^ 26 := by unfold wordAbs32; norm_num
  have e1 : wordAbs32 0x32ffffff = 16777215 / 2 ^ 49 := by unfold wordAbs32; norm_num
  rw [e0] at hlo
  rw [e1] at hhi
  set v := val x with hv
  have hv0 : 0 ≤ v := by linarith only [hlo]
  obtain ⟨a1, a2⟩ := arcsin_near hv0 (by linarith only [hhi])
  have hv3 : v ^ 3 / 4 ≤ 1 / 2 ^ 74 := by
    have : v ^ 3 ≤ (1 / 2 ^ 24) ^ 3 := pow_le_pow_left₀ hv0 (by linarith only [hhi]) 3
    norm_num at this ⊢; linarith only [this]
  unfold GoodC atanfB
  rw [arccos_eq_pi_div_two_sub_arcsin]
  set F := π / 2 - arcsin v with hF
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hF1 : 1 ≤ F := by linarith only [a2, hv3, hhi, h1, hF]
  have hF0 : 0 < F := by linarith only [hF1]
  have hF2 : F < 2 := by linarith only [a1, hv0, h2, hF]
  rw [abs_of_pos hF0]
  rcases hne with h | h
  · have hle := val_le_word hx (c := 0x328885a1) (by norm_num) h (by omega)
    have e : wordAbs32 0x328885a1 = 8947105 / 2 ^ 49 := by unfold wordAbs32; norm_num
    rw [e] at hle
    refine good_of_near (KB := 0) (by norm_num) (by norm_num; exact hF1) (by norm_num; exact hF2)
      (by positivity) (by linarith only [hF0]) (N := 13176795) ?_
    intro z hz
    rw [ulpE_zero, abs_lt]
    rcases hz with rfl | rfl <;> constructor <;> norm_num <;>
      linarith only [h1, h2, a1, a2, hv3, hle, hv0, hF]
  · have hge := val_ge_word hx (c := 0x328885a5) (by norm_num) h (by omega)
    have e : wordAbs32 0x328885a5 = 8947109 / 2 ^ 49 := by unfold wordAbs32; norm_num
    rw [e] at hge
    refine good_of_near (KB := 0) (by norm_num) (by norm_num; exact hF1) (by norm_num; exact hF2)
      (by positivity) (by linarith only [hF0]) (N := 13176794) ?_
    intro z hz
    rw [ulpE_zero, abs_lt]
    rcases hz with rfl | rfl <;> constructor <;> norm_num <;>
      linarith only [h1, h2, a1, a2, hv3, hge, hhi, hF]

end Mathri.Atan.F32.CR
