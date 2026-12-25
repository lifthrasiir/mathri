/-
The rounding test of the two-stage binary64 `atan2` and `atan2pi` (`Mathri.Atan2.z2T`): that of
`Mathri.Atan.F64.CR.ZTest` with the constant `c = 1 + 2^-9`, and without FMA `RN(RN(r·c) + y) = y` for
the exact residual `r`. The rounded product is at least `r·(c - 2^-20)`, so the sum with the exact
smaller product rounds to `y` too (`z2T_acc`), and a residual below `2^-1000` decides nothing.
-/
module

public import Mathri.Atan.F64.CR.ZTest
public import Mathri.Atan2.F32.CR.Row.Fn
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan2.Row (ma)

set_option exponentiation.threshold 2000

/-- The test: equal to `s + L` when it accepts. -/
def z2T (fm : Bool) (s L : Binary64) : Binary64 := ma fm (L - (s + L - s)) (d64 wCy) (s + L)

theorem z2T_true (s L : Binary64) : z2T true s L = ztT s L (d64 wCy) := rfl

/-- A tiny term does not move a grid point. -/
private theorem rn_tiny {y v : ℝ} (hy : OnGrid y) (h0 : 1 / 2 ^ 200 ≤ |y|) (hv : |v| ≤ 1 / 2 ^ 900) :
    Model.roundAt fmt (v + y) = y := by
  by_contra hne
  have h1 := zt_gap hy (onGrid_roundAt (v + y)) (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0) hne
  have h2 := round_nearest hy (v + y)
  have h3 := abs_sub_le (Model.roundAt fmt (v + y)) (v + y) y
  rw [show y - (v + y) = -v by ring, abs_neg] at h2
  rw [add_sub_cancel_right] at h3
  have h4 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 300 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [h0, h1, h2, h3, h4, hv]

/-- The smaller product is accepted too. -/
private theorem z2T_acc {r c w y : ℝ} (hy : OnGrid y) (h0 : 1 / 2 ^ 200 ≤ |y|)
    (hc : c = 1 + 1 / 2 ^ 9) (hw : |w - r * c| ≤ 1 / 9007199254740992 * |r * c| + η)
    (h : Model.roundAt fmt (w + y) = y) :
    Model.roundAt fmt (r * (1 + 1 / 2 ^ 9 - 1 / 2 ^ 20) + y) = y := by
  have hη : η ≤ 1 / 2 ^ 1060 := by
    rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg]; norm_cast; rw [one_div]]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ey := roundAt_of_onGrid hy
  rcases le_total |r| (1 / 2 ^ 1000) with hs | hs
  · refine rn_tiny hy h0 ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 9 - 1 / 2 ^ 20)]
    have h4 : (1 : ℝ) / 2 ^ 1000 * 2 ≤ 1 / 2 ^ 900 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (1 : ℝ) * 2 * 2 ^ 900 = 2 ^ 901 := by rw [show 901 = 900 + 1 by norm_num, pow_succ]; ring
        _ ≤ 1 * 2 ^ 1000 := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := mul_le_mul hs (show (1 + 1 / 2 ^ 9 - 1 / 2 ^ 20 : ℝ) ≤ 2 by norm_num) (by norm_num)
      (by positivity)
    exact this.trans h4
  have h5 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 1000 * (1 / 2 ^ 60) := by
    rw [one_div_mul_one_div, ← pow_add]
  rw [abs_mul, show |c| = c from abs_of_pos (by rw [hc]; norm_num), hc] at hw
  have hw' := abs_le.1 hw
  rcases le_total 0 r with h1 | h1
  · rw [abs_of_nonneg h1] at hw' hs
    have k1 : r * (1 + 1 / 2 ^ 9 - 1 / 2 ^ 20) ≤ w := by linarith only [hw'.1, hs, h5, hη]
    refine le_antisymm ?_ ?_
    · exact (Model.roundAt_mono fmt (add_le_add k1 le_rfl)).trans h.le
    · conv_lhs => rw [← ey]
      exact Model.roundAt_mono fmt (le_add_of_nonneg_left (mul_nonneg h1 (by norm_num)))
  · rw [abs_of_nonpos h1] at hw' hs
    have k1 : w ≤ r * (1 + 1 / 2 ^ 9 - 1 / 2 ^ 20) := by linarith only [hw'.2, hs, h5, hη]
    refine le_antisymm ?_ ?_
    · conv_rhs => rw [← ey]
      exact Model.roundAt_mono fmt (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg h1 (by norm_num)))
    · exact h.ge.trans (Model.roundAt_mono fmt (add_le_add k1 le_rfl))

/-- **The rounding test** for the kernels' error. -/
theorem z2_test (fm : Bool) {s L : Binary64} {f : ℝ} (h : ZNear (19 / 10 / 2 ^ 64) s L f)
    (hacc : bits64 (z2T fm s L) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  have hd := of_decodes (w := wCy) (q := 1 + 1 / 2 ^ 9) (by decide +kernel)
  have vc : val (d64 wCy) = 1 + 1 / 2 ^ 9 := by rw [hd.2]; push_cast; ring
  cases fm
  swap
  · exact zt_near h (by norm_num) (by norm_num) hd.1 (by rw [vc]; norm_num) (by rw [vc]; norm_num)
      (by rw [vc]; norm_num) hacc
  obtain ⟨k0, k1, k2, k3⟩ := h.pre (by norm_num) (by norm_num)
  obtain ⟨fy, hyb, hy0, fr, vr, hrb⟩ := zt_parts h.1 h.2.1 k0 k1 k2
  have ha := congrArg val (zt_bits hacc)
  change val ((L - (s + L - s)) * d64 wCy + (s + L)) = val (s + L) at ha
  refine ⟨fy, ?_⟩
  show val (s + L) = _
  unfold ztY at k3
  generalize L - (s + L - s) = r at *
  generalize s + L = y at *
  have hcb : |val (d64 wCy)| ≤ 2 := by rw [vc, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fw, ew, bw⟩ := rn_mul fr hd.1 hrb hcb (by norm_num)
  have hs := add_fin fw fy (by
    refine le_trans ?_ (show (2 : ℝ) ^ 22 ≤ 2 ^ (1023 : ℤ) by norm_num)
    have := abs_add_le (val (r * d64 wCy)) (val y)
    linarith only [this, bw, hyb])
  rw [add_val hs] at ha
  rw [u_eq] at ew
  refine zt_real (c := 1 + 1 / 2 ^ 9 - 1 / 2 ^ 20) (r := val r) (eps := 1001 / 1000 * (19 / 10 / 2 ^ 64))
    (onGrid_val fy) (le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) hy0) (by norm_num) (by norm_num)
    (z2T_acc (onGrid_val fy) hy0 vc ew ha) ?_
  rw [vr]; convert k3 using 2; ring

end Mathri.Atan2
