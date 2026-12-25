/-
Results next to and below `2^-1022` for the binary64 powers: a kernel's `z` for `2^128·V`, scaled down by one more
product (`dn`). A normal result stays as it is; a subnormal one is rounded once more, by at most half of the least
binary64, where an ulp of `z` counts half as much or less (`down`).
-/
module

public import Mathri.Pow.Spec
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^-128`. -/
def wDn : ℕ := 0x37f0000000000000

/-- `z·2^-128`. -/
def dn (z : Binary64) : Binary64 := z * d64 wDn

private theorem dn_val : Fin64 (d64 wDn) ∧ val (d64 wDn) = 2 ^ (-128 : ℤ) := by
  have := of_decodes (w := wDn) (q := 1 / 2 ^ 128) (by decide +kernel)
  exact ⟨this.1, by rw [this.2, zpow_neg]; push_cast; rw [one_div]; norm_cast⟩

/-- **The scaled result**: within `2^p` ulp where `z` is, if `z` is better by half of the least binary64 (scaled) below
the normal numbers. -/
theorem down {z : Binary64} {V : ℝ} {p : ℤ} (fz : Fin64 z) (V0 : 0 < V) (z1 : |val z| ≤ 2 ^ (1023 : ℤ))
    (h1 : |val z - V * 2 ^ (128 : ℤ)| ≤ 2 ^ p * ulp (V * 2 ^ (128 : ℤ)))
    (h2 : |val z| < 2 ^ (-894 : ℤ) →
      |val z - V * 2 ^ (128 : ℤ)| ≤ (2 ^ p - 1 / 2) * 2 ^ (-946 : ℤ)) :
    Fin64 (dn z) ∧ |val (dn z) - V| ≤ 2 ^ p * ulp V := by
  obtain ⟨fc, vc⟩ := dn_val
  have k0 := two_zpow_pos (-128)
  have kk : (2 : ℝ) ^ (128 : ℤ) * 2 ^ (-128 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have P := two_zpow_pos p
  have fd : Fin64 (dn z) := mul_fin fz fc (by
    rw [vc, abs_mul, abs_of_pos k0]
    refine (mul_le_mul z1 (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) k0.le (two_zpow_pos _).le).trans ?_
    rw [mul_one])
  refine ⟨fd, ?_⟩
  have vd : val (dn z) = Model.roundAt fmt (val z * 2 ^ (-128 : ℤ)) := by
    unfold dn at fd ⊢; rw [mul_val fd, vc]
  have eD : ∀ c : ℝ, |val z - V * 2 ^ (128 : ℤ)| ≤ c → |val z * 2 ^ (-128 : ℤ) - V| ≤ c * 2 ^ (-128 : ℤ) := fun c h => by
    rw [show val z * 2 ^ (-128 : ℤ) - V = (val z - V * 2 ^ (128 : ℤ)) * 2 ^ (-128 : ℤ) by
      rw [sub_mul, mul_assoc, kk, mul_one], abs_mul, abs_of_pos k0]
    exact mul_le_mul_of_nonneg_right h k0.le
  have aw : |val z * 2 ^ (-128 : ℤ)| = |val z| * 2 ^ (-128 : ℤ) := by rw [abs_mul, abs_of_pos k0]
  have es : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-894 : ℤ) * 2 ^ (-128 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have u0 : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp V := by
    obtain ⟨c, hc, hu, -, -⟩ := ulp_spec V
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rcases le_or_gt ((2 : ℝ) ^ (-894 : ℤ)) |val z| with g | g
  · -- a normal result
    have w1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z * 2 ^ (-128 : ℤ)| := by
      rw [aw, es]; exact mul_le_mul_of_nonneg_right g k0.le
    rw [vd, roundAt_mul_two_zpow (-128) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans g) w1,
      roundAt_of_onGrid (onGrid_val fz)]
    refine (eD _ h1).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ P.le
    have V1 : 0 < V * 2 ^ (128 : ℤ) := mul_pos V0 (two_zpow_pos _)
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) V with v | v
    · refine le_of_eq ?_
      have e : V * 2 ^ (128 : ℤ) * 2 ^ (-128 : ℤ) = V := by rw [mul_assoc, kk, mul_one]
      have := ulp_mul_two_zpow (v := V * 2 ^ (128 : ℤ)) (-128) (by
        rw [abs_of_pos V1]; exact v.trans (le_mul_of_one_le_right V0.le (one_le_zpow₀ (by norm_num) (by norm_num))))
        (by rw [e, abs_of_pos V0]; exact v)
      rw [e] at this; exact this.symm
    · have a := ulp_le_of_lt (v := V * 2 ^ (128 : ℤ)) (E := -894) V1.ne' (by norm_num) (by
        rw [abs_of_pos V1]
        refine (mul_lt_mul_of_pos_right v (two_zpow_pos _)).trans_eq ?_
        rw [← zpow_add₀ (by norm_num)]; norm_num)
      refine (mul_le_mul_of_nonneg_right a k0.le).trans (le_trans ?_ u0)
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · have w1 : |val z * 2 ^ (-128 : ℤ)| < 2 ^ (-1022 : ℤ) := by
      rw [aw, es]; exact mul_lt_mul_of_pos_right g k0
    have r : |Model.roundAt fmt (val z * 2 ^ (-128 : ℤ)) - val z * 2 ^ (-128 : ℤ)| ≤ 1 / 2 * 2 ^ (-1074 : ℤ) := by
      by_cases hz : val z * 2 ^ (-128 : ℤ) = 0
      · rw [hz, roundAt_of_onGrid onGrid_zero, sub_zero, abs_zero]; positivity
      · have a := Model.abs_roundAt_sub_le fmt (val z * 2 ^ (-128 : ℤ))
        have b := ulp_le_of_lt (E := -1021) hz le_rfl (w1.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
        rw [show (-1021 : ℤ) - 53 = -1074 by norm_num] at b
        have c : Model.halfUlpAt fmt (val z * 2 ^ (-128 : ℤ)) = 1 / 2 * ulp (val z * 2 ^ (-128 : ℤ)) := by
          unfold Model.halfUlpAt ulp; ring
        rw [c] at a
        exact a.trans (mul_le_mul_of_nonneg_left b (by norm_num))
    have d := eD _ (h2 g)
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (-946 : ℤ) + -128 = -1074 by norm_num] at d
    rw [vd]
    have t := abs_sub_le (Model.roundAt fmt (val z * 2 ^ (-128 : ℤ))) (val z * 2 ^ (-128 : ℤ)) V
    have m := mul_le_mul_of_nonneg_left u0 P.le
    exact t.trans ((add_le_add r d).trans (le_trans (le_of_eq (by ring)) m))

end Mathri.Pow.F64
