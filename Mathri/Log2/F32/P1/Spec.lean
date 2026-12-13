/-
The binary32 `log2f_p1` and `logf_p1` (`Mathri.Log2.lq32F`) against their promises: within 2 ulp.

On a positive normal `x` (read off the word, which also excludes NaN, ±∞, zeros and negatives) the
fast path is within 2 ulp (`lq32Fast_spec`). Elsewhere the result is the fallback's, `p0`, which
keeps the ends of `Log2SpecEnds32` and is within 1 ulp (`lq32F_spec`).
-/
module

public import Mathri.Log2.F32.P1.Core
public import Mathri.Log2.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The test of the fast path holds only on positive normal words. -/
private theorem lq32_cond {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wMinN32.toNat = 2 ^ 23 from rfl, show wNormW32.toNat = 0x7f000000 from rfl] at h
  omega

/-- A positive normal word is finite and positive. -/
private theorem lq32_pos {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) : Fin32 x ∧ 0 < val x := by
  obtain ⟨hf, hv⟩ := f32_self h1 h2
  refine ⟨hf, ?_⟩
  rw [hv, wordAbs32]
  exact mul_pos (by positivity) (zpow_pos (by norm_num) _)

/-- **Within 2 ulp** of `log_b x`, from a fallback within 1 ulp that keeps the ends. -/
theorem lq32F_spec {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : ∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (slow x) ∧
      |val (slow x) - Real.log (val x) / baseL b2| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / baseL b2))
    (he : Log2SpecEnds32 slow) :
    (∀ x : Binary32, Fin32 x → 0 < val x → Fin32 (lq32F P slow x) ∧
      |val (lq32F P slow x) - Real.log (val x) / baseL b2| ≤
        2 ^ (1 : ℤ) * ulp (Real.log (val x) / baseL b2)) ∧ Log2SpecEnds32 (lq32F P slow) := by
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 0 < val x) → lq32F P slow x = slow x := by
    intro x hx
    unfold lq32F
    rw [ite_eq_right_iff.2 (fun h => absurd (lq32_pos (lq32_cond h).1 (lq32_cond h).2) hx)]
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := he
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - wMinN32).toNat < wNormW32.toNat
    · have hq : lq32F P slow x = lq32Fast P x := by unfold lq32F; rw [ite_eq_left hc]
      rw [hq, zpow_one]
      exact lq32Fast_spec hI (lq32_cond hc).1 (lq32_cond hc).2
    · have hq : lq32F P slow x = slow x := by unfold lq32F; rw [ite_eq_right hc]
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

/-- **`log2f_p1`**: within 2 ulp, with no axiom. -/
private theorem lq32F_log2 {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst true P ch cl c0 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : Log2Spec32 slow 0) : Log2Spec32 (lq32F P slow) 1 := by
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by
    rw [baseL_true]; rfl
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lq32F_spec hI (slow := slow) (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

/-- **`log2f_p1`** as a program, around a fallback `f0` (`p0`). -/
theorem lq32Fn_log2 {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst true P ch cl c0 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : Log2Spec32 f0.run 0) (name : String) : Log2Spec32 (lq32Fn P f0.body name).run 1 := by
  rw [show (lq32Fn P f0.body name).run = lq32F P f0.run from
    funext (lq32Fn_run P (fun _ => rfl) name)]
  exact lq32F_log2 hI hs

end Mathri.Log2
