/-
The numerator `A - (A + B) p` for small parameters: the sum of `sumX` with its factors `b₁ + a₂` and `p₁` (`tnCore_spec`).
-/
module

public import Mathri.Special.BetaincInv.F64.SumX
public import Mathri.Special.BetaincReg.F64.DWMul
public import Mathri.Special.BetaincInv.F64.IrC
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64
open Mathri.Special.GammaIncInv.F64 (absD absD_val)

set_option exponentiation.threshold 2000

/-- `A₁ - (b₁ + a₂) p₁`. -/
noncomputable def tnCore (f : Bool) (A1 b1 a2 p1 : Binary64) : Pair :=
  let r := t2s b1 a2
  sumXF A1 (r.1 * p1) (mulE f r.1 p1 (r.1 * p1)) (r.2 * p1)
    (if (decide ((d64 0xdf0000000000000) < (absD r.2))) = true then (mulE f r.2 p1 (r.2 * p1)) else (d64 0x0))

/-- **The numerator**: nearly exact, but for `2^-850` when the error of `b₁ + a₂` is below `2^-800` and not 0. -/
theorem tnCore_spec (f : Bool) {A1 b1 a2 p1 : Binary64} (fA : Fin64 A1) (fb : Fin64 b1) (fa : Fin64 a2) (fp : Fin64 p1) (A0 : 1 ≤ val A1) (A2 : val A1 ≤ 2)
    (b0 : 1 ≤ val b1) (b2 : val b1 ≤ 2) (a0 : 0 ≤ val a2) (a4 : val a2 ≤ 4) (p0 : 1 / 16 ≤ val p1) (p4 : val p1 ≤ 4) :
    ∃ δ : ℝ, Dw 16 (tnCore f A1 b1 a2 p1) (val A1 - (val b1 + val a2) * val p1 + δ) ∧ Nm (tnCore f A1 b1 a2 p1) ∧ |δ| ≤ 1 / 2 ^ 850 ∧
      (δ = 0 ∨ val (t2s b1 a2).2 ≠ 0 ∧ |val (t2s b1 a2).2| ≤ 1 / 2 ^ 800) := by
  have B9 : (8 : ℝ) ≤ 2 ^ 895 := by norm_num
  have p0' : 0 < val p1 := by linarith only [p0]
  have ap := abs_of_pos p0'
  obtain ⟨f0, f1, R⟩ := t2s_x fb fa (by rw [abs_of_pos (by linarith only [b0])]; exact le_trans (by linarith only [b2]) (by norm_num : (2 : ℝ) ≤ 2 ^ 899))
    (by rw [abs_of_nonneg a0]; exact a4.trans (by norm_num))
  unfold tnCore
  dsimp only
  have sm := R.sum
  have er := R.err
  generalize (t2s b1 a2).1 = r0 at *
  generalize (t2s b1 a2).2 = r1 at *
  have r0l : 1 / 2 ≤ |val r0| := by
    have h := abs_sub_abs_le_abs_sub (val r0 + val r1) (val r1)
    rw [add_sub_cancel_right, sm, abs_of_pos (by linarith only [b0, a0] : 0 < val b1 + val a2)] at h
    linarith only [h, er, b0, a0, abs_nonneg (val r0)]
  have r0h : |val r0| ≤ 7 := by
    have h := abs_sub (val r0 + val r1) (val r1)
    rw [add_sub_cancel_right, sm, abs_of_pos (by linarith only [b0, a0] : 0 < val b1 + val a2)] at h
    linarith only [h, er, b2, a4, abs_nonneg (val r0)]
  have r1h : |val r1| ≤ 7 / 2 ^ 53 := er.trans (by linarith only [r0h])
  have q0 : |val r0 * val p1| = |val r0| * val p1 := by rw [abs_mul, ap]
  have q1 : 1 / 32 ≤ |val r0| * val p1 := by have := mul_le_mul r0l p0 (by norm_num) (abs_nonneg _); linarith only [this]
  have q2 : |val r0| * val p1 ≤ 28 := by have := mul_le_mul r0h p4 p0'.le (by norm_num); linarith only [this]
  obtain ⟨fq, fg, vg, eg⟩ := mulE_wide f f0 fp (le_trans (by norm_num) r0l) (by linarith only [r0h, B9]) (by rw [ap]; exact le_trans (by norm_num) p0)
    (by rw [ap]; linarith only [p4, B9]) (by rw [q0]; exact le_trans (by norm_num) q1) (by rw [q0]; exact q2.trans (by norm_num))
  have qq : |val r0 * val p1| ≤ 9 / 8 * |val (r0 * p1)| := by
    have h := abs_sub_abs_le_abs_sub (val r0 * val p1) (val (r0 * p1))
    rw [abs_sub_comm] at h
    linarith only [h, eg, abs_nonneg (val r0 * val p1)]
  have qh : |val (r0 * p1)| ≤ 2 ^ 850 := by
    have h := abs_sub_abs_le_abs_sub (val (r0 * p1)) (val r0 * val p1)
    have : (64 : ℝ) ≤ 2 ^ 850 := by norm_num
    linarith only [h, eg, q0, q2, this, abs_nonneg (val r0 * val p1)]
  have gb : |val (mulE f r0 p1 (r0 * p1))| ≤ |val (r0 * p1)| / 2 ^ 51 := by
    rw [vg, abs_sub_comm]; linarith only [eg, qq, abs_nonneg (val (r0 * p1))]
  have aA : |val A1| ≤ 2 ^ 850 := by rw [abs_of_pos (by linarith only [A0])]; exact A2.trans (by norm_num)
  have h1 : |val r1 * val p1| ≤ |val r0| * val p1 / 2 ^ 53 := by
    rw [abs_mul, ap]; have := mul_le_mul_of_nonneg_right er p0'.le; linarith only [this]
  have q3 : |val r0| * val p1 ≤ 9 / 8 * |val (r0 * p1)| := by rw [← q0]; exact qq
  obtain ⟨fh, -, eh⟩ := op_mul f1 fp (h1.trans (by linarith only [q2, (by norm_num : (28 : ℝ) ≤ 2 ^ 1000)]))
  have hb : |val (r1 * p1)| ≤ |val (r0 * p1)| / 2 ^ 51 := by
    have h := abs_sub_abs_le_abs_sub (val (r1 * p1)) (val r1 * val p1)
    linarith only [h, eh, h1, q3, q1, abs_nonneg (val r1 * val p1), (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 32))]
  -- the last error
  obtain ⟨fc, vc⟩ := of_decodes (w := 0xdf0000000000000) (q := 1 / 2 ^ 800) (by decide +kernel)
  obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  push_cast at vc vz
  obtain ⟨far, var⟩ := absD_val f1
  have K : ∃ k : Binary64, (if (decide ((d64 0xdf0000000000000) < (absD r1))) = true then (mulE f r1 p1 (r1 * p1)) else (d64 0x0)) = k ∧ Fin64 k ∧
      |val k| ≤ |val (r1 * p1)| / 2 ^ 51 ∧ |val r1 * val p1 - val (r1 * p1) - val k| ≤ 1 / 2 ^ 850 ∧
      (val r1 * val p1 - val (r1 * p1) - val k = 0 ∨ val r1 ≠ 0 ∧ |val r1| ≤ 1 / 2 ^ 800) := by
    refine ⟨_, rfl, ?_⟩
    by_cases c : 1 / 2 ^ 800 < |val r1|
    · rw [ite_eq_left (decide_eq_true ((lt_iff fc far).2 (by rw [vc, var]; exact c)))]
      have w1 : |val r1 * val p1| = |val r1| * val p1 := by rw [abs_mul, ap]
      have w2 : 1 / 2 ^ 800 * (1 / 16) ≤ |val r1| * val p1 := mul_le_mul c.le p0 (by norm_num) (abs_nonneg _)
      obtain ⟨-, fk, vk, ek⟩ := mulE_wide f f1 fp (le_trans (by norm_num) c.le) (by linarith only [r1h, B9]) (by rw [ap]; exact le_trans (by norm_num) p0)
        (by rw [ap]; linarith only [p4, B9]) (by rw [w1]; exact le_trans (by norm_num) w2)
        (h1.trans (by linarith only [q2, B9, (by norm_num : (2 : ℝ) ^ 895 = 2 ^ 5 * 2 ^ 890), (by norm_num : (28 : ℝ) ≤ 2 ^ 895)]))
      refine ⟨fk, ?_, ?_, .inl ?_⟩
      · have h := abs_sub_abs_le_abs_sub (val r1 * val p1) (val (r1 * p1))
        rw [vk]
        rw [abs_sub_comm] at ek
        linarith only [h, ek, abs_nonneg (val r1 * val p1)]
      · rw [vk, sub_self, abs_zero]; positivity
      · rw [vk, sub_self]
    · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fc far, vc, var]; exact c)]
      have c' := not_lt.1 c
      refine ⟨fz, by rw [vz, abs_zero]; positivity, ?_, ?_⟩
      · rw [vz, sub_zero, abs_sub_comm]
        have : |val r1 * val p1| ≤ 1 / 2 ^ 800 * 4 := by rw [abs_mul, ap]; exact mul_le_mul c' p4 p0'.le (by positivity)
        linarith only [this, eh, (by norm_num : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 800 * 4) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 850)]
      · by_cases z : val r1 = 0
        · left
          have : val (r1 * p1) = 0 := by rw [mul_exact fh (by rw [z, zero_mul]; exact onGrid_zero), z, zero_mul]
          rw [z, this, vz]; ring
        · exact .inr ⟨z, c'⟩
  obtain ⟨k, ek, fk, k1, k2, k3⟩ := K
  rw [ek]
  obtain ⟨m, nm⟩ := sumX fA fq fg fh fk aA qh gb hb k1
  refine ⟨val r1 * val p1 - val (r1 * p1) - val k, ?_, nm, k2, k3⟩
  convert m using 1
  rw [vg, ← sm]; ring

end Mathri.Special.BetaincInv.F64
