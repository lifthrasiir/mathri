/-
The FMA-free binary32 `log2f_p1` and `logf_p1` (`Mathri.Log2.lqn32F`) against their promises:
within 2 ulp, with no axiom.

On a positive normal `x` the fast path is within 2 ulp (`lqn32Fast2_spec`, `lqn32FastE_spec`).
Elsewhere the result is the fallback's, the FMA-free `p0`, which keeps the ends of
`Log2SpecEnds32` and is within 1 ulp (`lqn32F_spec`).
-/
module

public import Mathri.Log2.F32.P1.NoFma.Red
import Mathri.Log2.F32.P1.NoFma.Core
public import Mathri.Log2.F32.P1.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The fast path**: within 2 ulp of `log_b x` on every positive normal `x`. -/
theorem lqn32Fast_spec {b2 : Bool} {N : LQN32Words} {ch cl c0 c1 c2 c3 c0h c0l : ℚ}
    (hI : LQN32Inst b2 N ch cl c0 c1 c2 c3 c0h c0l) (tab : Bool) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 (lqn32Fast N tab x) ∧
      |val (lqn32Fast N tab x) - Real.log (val x) / baseL b2| ≤
        2 * ulp (Real.log (val x) / baseL b2) := by
  cases b2
  · exact lqn32FastE_spec hI tab h1 h2
  · exact lqn32Fast2_spec hI tab h1 h2

/-- **Within 2 ulp** of `log_b x`, from a fallback within 1 ulp that keeps the ends. -/
theorem lqn32F_spec {b2 : Bool} {N : LQN32Words} {ch cl c0 c1 c2 c3 c0h c0l : ℚ}
    (hI : LQN32Inst b2 N ch cl c0 c1 c2 c3 c0h c0l) (tab : Bool)
    {slow : Binary32 → Binary32}
    (hs : ∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (slow x) ∧
      |val (slow x) - Real.log (val x) / baseL b2| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / baseL b2))
    (he : Log2SpecEnds32 slow) :
    (∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (lqn32F N tab slow x) ∧
      |val (lqn32F N tab slow x) - Real.log (val x) / baseL b2| ≤
        2 ^ (1 : ℤ) * ulp (Real.log (val x) / baseL b2)) ∧ Log2SpecEnds32 (lqn32F N tab slow) := by
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 0 < val x) → lqn32F N tab slow x = slow x := by
    intro x hx
    unfold lqn32F
    rw [ite_eq_right_iff.2 (fun h => absurd (lq32_pos (lq32_cond h).1 (lq32_cond h).2) hx)]
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := he
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat
    · have hq : lqn32F N tab slow x = lqn32Fast N tab x := by unfold lqn32F; rw [ite_eq_left hc]
      rw [hq, zpow_one]
      exact lqn32Fast_spec hI tab (lq32_cond hc).1 (lq32_cond hc).2
    · have hq : lqn32F N tab slow x = slow x := by unfold lqn32F; rw [ite_eq_right hc]
      rw [hq]
      obtain ⟨hf, hb⟩ := hs x hx hpos
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans
        (ulp_ge (Real.log (val x) / baseL b2))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [hc.2, h])]
    exact hz x hx h
  · rw [hslow x (fun hc => by linarith only [hc.2, h])]
    exact hneg x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **`log2f_p1` without FMA** as a program, around a fallback `f0` (the FMA-free `p0`). -/
theorem lqn32Fn_log2 {N : LQN32Words} {ch cl c0 c1 c2 c3 c0h c0l : ℚ}
    (hI : LQN32Inst true N ch cl c0 c1 c2 c3 c0h c0l) (tab : Bool) {f0 : Mathri.IR.Fn1}
    (hs : Log2Spec32 f0.run 0) (name : String) :
    Log2Spec32 (lqn32Fn N tab f0.body name).run 1 := by
  rw [show (lqn32Fn N tab f0.body name).run = lqn32F N tab f0.run from
    funext (lqn32Fn_run N tab (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by
    rw [baseL_true]; rfl
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lqn32F_spec hI tab (slow := f0.run)
    (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log2
