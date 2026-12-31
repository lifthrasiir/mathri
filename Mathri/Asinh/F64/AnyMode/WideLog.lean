/-
Extending the FMA reductions past 2^25. Both hyperbolic logarithms are
close enough to log(2a) that the same directed kernel can use c = 0.
-/
module

public import Mathri.Asinh.F64.AnyMode.LnAdd
import Mathri.Asinh.F64.AnyMode.NoFma.Dom
import Mathri.Log2.F64.Spec
import Mathri.Log.F64.AnyMode.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh.NF FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- At a ≥ 2^25, the omitted log term is at most 2^-56 of the answer. -/
theorem wideLog_tail {a σ : ℝ} (ha : 2 ^ 25 ≤ a) (hs : σ = 1 ∨ σ = -1) :
    let T := Real.log (a + √(a ^ 2 + σ))
    17 ≤ Real.log (2 * a) ∧ |Real.log (2 * a) - T| ≤ |T| / 2 ^ 56 := by
  intro T
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have h2 : 2 ^ 26 ≤ 2 * a := by linarith only [ha]
  have hl : 17 ≤ Real.log (2 * a) := by
    have h1 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, Real.log_two_gt_d9]
  set y := (a ^ 2)⁻¹ with hy
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1 / 2 ^ 50 := by
    rw [hy, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (2:ℝ)^50 ≤ (2^25)^2) (pow_le_pow_left₀ (by norm_num) ha 2))
  have y2 := mul_le_mul_of_nonneg_left y1 y0.le
  have e := (nf_log_far hs y0 y1).1
  have hσ : |σ * y / 4| = y / 4 := by
    rcases hs with rfl | rfl <;> simp [abs_div, abs_of_pos y0]
  have b : |Real.log ((1 + √(1 + σ * y)) / 2)| ≤ 17 / 2 ^ 56 - 1 / 2 ^ 100 := by
    have k := abs_sub_abs_le_abs_sub (Real.log ((1 + √(1 + σ * y)) / 2)) (σ * y / 4)
    rw [hσ] at k
    rw [← sq] at y2
    linarith only [k, e, y2, y1]
  refine ⟨hl, ?_⟩
  have nonneg : 0 ≤ 1 + σ * y := by
    rcases hs with rfl | rfl <;> linarith only [y0, y1]
  unfold T
  rw [nf_split ha0 nonneg, sub_add_cancel_left, abs_neg]
  have := le_abs_self (Real.log (2 * a) + Real.log ((1 + √(1 + σ * y)) / 2))
  linarith only [this, hl, b, (abs_le.1 b).1]

/-- One exact doubling followed by the existing logarithm with zero correction. -/
noncomputable def wideLog (quick : Bool) (m : Mode) (W : L64Words) (a : Binary64) : Binary64 :=
  lnSumM quick m W (ExecFloat.Binary.add a a m) (d64 0)

theorem wideLog_spec (quick : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (fa : Fin64 a) (ha0 : 2 ^ 25 ≤ val a) (ha1 : val a ≤ 2 ^ 1023 - 2 ^ 970)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    let T := Real.log (val a + √(val a ^ 2 + σ))
    Fin64 (wideLog quick m W a) ∧ |val (wideLog quick m W a) - T| ≤ 2 ^ lnGrade quick * ulp T := by
  obtain ⟨ft, vt⟩ := nf_double m fa ha0 ha1
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vz
  obtain ⟨hl, e⟩ := wideLog_tail ha0 hs
  refine lnSumM_spec quick hI hP htab2 hm ft ?_ fz ?_ ?_ ?_
  · rw [vt]; linarith only [ha0]
  · rw [vt]; linarith only [hl]
  · rw [vt, vz, abs_zero]; linarith only [hl]
  · rw [vt, vz, add_zero]; exact e

end Mathri.Asinh
