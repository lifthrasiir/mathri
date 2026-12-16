/-
The FMA-free binary32 `log2f_pN` and `logf_pN` (`Mathri.Log2.lpn32F`) against their promises:
within `2^N` ulp.

On a positive normal `x` the fast path is within `2^N` ulp (`lpn32Fast_spec`); elsewhere the result
is the fallback's, the FMA-free `p0`, which keeps the ends of `Log2SpecEnds32` and is within 1 ulp
(`lpn32F_spec`).
-/
module

public import Mathri.Log2.F32.NoFma.PnCore
public import Mathri.Log2.Spec
import Mathri.Log2.F32.P1.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **Within `2^N` ulp** of `log_b x`, from a fallback within 1 ulp that keeps the ends. -/
theorem lpn32F_spec {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst b2 P ch cs φ N M) {slow : Binary32 → Binary32}
    (hs : ∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (slow x) ∧
      |val (slow x) - Real.log (val x) / baseL b2| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / baseL b2))
    (he : Log2SpecEnds32 slow) :
    (∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (lpn32F P slow x) ∧
      |val (lpn32F P slow x) - Real.log (val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (val x) / baseL b2)) ∧ Log2SpecEnds32 (lpn32F P slow) := by
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 0 < val x) → lpn32F P slow x = slow x := by
    intro x hx
    unfold lpn32F
    rw [ite_eq_right_iff.2 (fun h => absurd (lq32_pos (lq32_cond h).1 (lq32_cond h).2) hx)]
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := he
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat
    · have hq : lpn32F P slow x = lpn32Fast P x := by unfold lpn32F; rw [ite_eq_left hc]
      rw [hq]
      exact lpn32Fast_spec hI (lq32_cond hc).1 (lq32_cond hc).2
    · have hq : lpn32F P slow x = slow x := by unfold lpn32F; rw [ite_eq_right hc]
      rw [hq]
      obtain ⟨hf, hb⟩ := hs x hx hpos
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans
        (ulp_ge (Real.log (val x) / baseL b2))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (N : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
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

/-- **`log2f_pN` without FMA** as a program, around a fallback `f0` (the FMA-free `p0`). -/
theorem lpn32Fn_log2 {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst true P ch cs φ N M) {f0 : Mathri.IR.Fn1}
    (hs : Log2Spec32 f0.run 0) (name : String) : Log2Spec32 (lpn32Fn P f0.body name).run N := by
  rw [show (lpn32Fn P f0.body name).run = lpn32F P f0.run from
    funext (lpn32Fn_run P (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by
    rw [baseL_true]; rfl
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lpn32F_spec hI (slow := f0.run)
    (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log2
