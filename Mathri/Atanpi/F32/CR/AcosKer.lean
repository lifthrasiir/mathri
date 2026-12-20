/-
The kernel of `mathri_acospif_cr` (`Mathri.Atanpi.aqpKerM`) on the word of `x`, `0 < |x| < 1`:
within `10·2^-52·acospi x` of `acospi x` (`aqpKer_acc`): the kernel of `mathri_acosf_cr` without
FMA is within `2^-49` relative (`Mathri.Atan.acosKer_acc`), the product by `RN(1/π)` adds `2^-51`
(`mul_invPi_err`).
-/
module

public import Mathri.Atanpi.F32.CR.AcosFn
public import Mathri.Atanpi.F32.CR.Ker
public import Mathri.Atan.F32.CR.CellPoly.AcosSpec
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Ops
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `arccos v` at least `2^-150` for `v ≤ 1 - 2^-24`. -/
private theorem arccos_ge {v : ℝ} (hv : v ≤ 1 - 1 / 2 ^ 24) : 1 / 2 ^ 150 ≤ arccos v := by
  have hc := one_sub_sq_div_two_le_cos (x := (1 : ℝ) / 2 ^ 150)
  have h1 : v ≤ cos (1 / 2 ^ 150) := by
    have : (1 : ℝ) - 1 / 2 ^ 24 ≤ 1 - (1 / 2 ^ 150) ^ 2 / 2 := by norm_num
    linarith only [hv, hc, this]
  have h2 := arccos_le_arccos h1
  rw [arccos_cos (by norm_num) (by have := pi_gt_three; linarith only [this])] at h2
  exact h2

/-- **The kernel of `mathri_acospif_cr`**: on the word of `x`, `0 < |x| < 1`, within
`10·2^-52·acospi x` of `acospi x`. -/
theorem aqpKer_acc (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {Tn : List (BitVec 64)}
    {E near : List (ℕ × ℕ)} (h : ACOK W c2 c4 c6 d Tn E near) {x : Binary32} (hx : F32.Fin32 x)
    (hx0 : F32.val x ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    Fin64 (aqpKerM m W Tn (F32.wordOf x)) ∧ 0 < acospiR (F32.val x) ∧
      |val (aqpKerM m W Tn (F32.wordOf x)) - acospiR (F32.val x)| ≤
        10 / 2 ^ 52 * acospiR (F32.val x) := by
  obtain ⟨fy, ey⟩ := acosKer_acc m h hx hx0 hw1
  obtain ⟨fp, ep⟩ := invPi_word
  have hv1 : F32.val x ≤ 1 - 1 / 2 ^ 24 := by
    have c := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
    have cv : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
    rw [cv] at c
    have : |F32.val x| ≤ 1 - 1 / 2 ^ 24 := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f7fffff ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f7fffff) with e | e
      · exact (c.1 e).le
      · exact (c.2.1 e).le
    exact (le_abs_self _).trans this
  have hA150 := arccos_ge hv1
  have hA : 0 < arccos (F32.val x) := lt_of_lt_of_le (by norm_num) hA150
  have hA4 : arccos (F32.val x) < 4 := by
    have := arccos_le_pi (F32.val x); have := pi_lt_four; linarith only [this, ‹arccos (F32.val x) ≤ π›]
  have hε : (1 : ℝ) / 2 ^ 49 ≤ 1 / 2 ^ 49 := le_rfl
  obtain ⟨hyp0, hlo, hhi⟩ := mul_invPi_range hA150 hA4 hε ey ep
  obtain ⟨fr, vr⟩ := mulM_spec m fy fp
    (by rw [abs_of_pos hyp0]; exact hhi.trans (by norm_num))
  have er := roundAtM_relErr m (by rw [abs_of_pos hyp0]; exact hlo)
  rw [← vr, abs_of_pos hyp0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at er
  refine ⟨fr, div_pos hA pi_pos, ?_⟩
  have hB : acospiR (F32.val x) = arccos (F32.val x) * (1 / π) := by unfold acospiR; ring
  rw [hB]
  have := mul_invPi_err hA hε ey ep er
  have hB0 : 0 ≤ arccos (F32.val x) * (1 / π) := by positivity
  have h' : (1 / 2 ^ 49 + 2 / 2 ^ 52 : ℝ) ≤ 10 / 2 ^ 52 := by norm_num
  exact this.trans (mul_le_mul_of_nonneg_right h' hB0)

end Mathri.Atanpi
