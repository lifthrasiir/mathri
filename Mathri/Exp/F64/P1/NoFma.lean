/-
The binary64 `exp_p1` without FMA (`Mathri.Exp.efP1nFn`) against its promise: within 2 ulp.

On `|x| < 700` (read off the word, which also excludes NaN and ±∞) the fast path is within 2 ulp
(`efP1nFast_spec`). Elsewhere the result is the slow program's, which keeps the ends of
`ExpSpecEnds64` and is within 1 ulp: `p0` without FMA (`Mathri.Exp.efnFn64_spec`).
-/
module

public import Mathri.Exp.F64.P1.NoFma.Kernel
public import Mathri.Exp.F64.P1.Spec

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **Within 2 ulp**, with no axiom, for a faithful slow program. -/
theorem efP1nFn_spec {V : Ef64P1Words} {inv : ℚ} {N : ℕ} {l2l : ℚ}
    (hI : Ef64P1nInst V inv N l2l) {slow : Fn1D} (hS : ExpSpec64 slow.run 0) (name : String) :
    ExpSpec64 (efP1nFn V slow name).run 1 := by
  rw [show (efP1nFn V slow name).run = efP1nF V slow.run from funext (efP1nFn_run V slow name)]
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hL1 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  -- off the fast path, the slow program
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 700) → efP1nF V slow.run x = slow.run x := by
    intro x hx
    unfold efP1nF
    rw [ite_eq_right_iff.2 (fun h => absurd (efP1_cond h) hx)]
  refine ⟨fun x hx hX => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wP1E.toNat
    · have he : efP1nF V slow.run x = efP1nFast V x := by unfold efP1nF; rw [ite_eq_left hc]
      rw [he, zpow_one]
      exact efP1nFast_spec hI hx (efP1_cond hc).2
    · have he : efP1nF V slow.run x = slow.run x := by unfold efP1nF; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx hX
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (Real.exp (val x)))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h, hL1])]
    exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h, hL1])]
    exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

end Mathri.Exp
