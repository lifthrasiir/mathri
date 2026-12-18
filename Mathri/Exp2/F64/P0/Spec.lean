/-
The fast binary64 `exp2_p0` (with and without FMA) against its promise (`Exp2Spec64 ... 0`).
-/
module

public import Mathri.Exp2.F64.P0.Kernel
import Mathri.Exp2.F64.P1.Spec

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem e64p0Wrap_spec {fast slow : Binary64 → Binary64}
    (hF : ∀ x : Binary64, Fin64 x → |val x| < 1012 →
      Fin64 (fast x) ∧ |val (fast x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x))
    (hS : Exp2Spec64 slow 0) : Exp2Spec64 (e64p0WrapF fast slow) 0 := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 1012) → e64p0WrapF fast slow x = slow x := by
    intro x hx
    unfold e64p0WrapF
    rw [ite_eq_right_iff.2 (fun h => absurd (p1_cond h) hx)]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wP1.toNat
    · have he : e64p0WrapF fast slow x = fast x := by unfold e64p0WrapF; rw [ite_eq_left hc]
      rw [he, zpow_zero, one_mul]
      exact hF x hx (p1_cond hc).2
    · have he : e64p0WrapF fast slow x = slow x := by unfold e64p0WrapF; rw [ite_eq_right hc]
      rw [he]
      exact hp0 x hx h1024
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h])]; exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h])]; exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **Fast `exp2_p0` with FMA is faithful**, with no axiom. -/
theorem e64p0FastFn_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {slow : Fn1D} (hS : Exp2Spec64 slow.run 0)
    (slowName name : String) : Exp2Spec64 (e64p0FastFn W T slow slowName name).run 0 := by
  rw [show (e64p0FastFn W T slow slowName name).run = e64p0WrapF (p0Fast W T) slow.run from
    funext (e64p0FastFn_run W T slow slowName name)]
  exact e64p0Wrap_spec (fun _ hx hxa => p0Fast_spec hI hx hxa) hS

/-- **Fast `exp2_p0` without FMA is faithful**, with no axiom. -/
theorem e64p0nFastFn_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P0FastInst W T c1 c2 c3 c4) {slow : Fn1D} (hS : Exp2Spec64 slow.run 0)
    (slowName name : String) : Exp2Spec64 (e64p0nFastFn W T slow slowName name).run 0 := by
  rw [show (e64p0nFastFn W T slow slowName name).run = e64p0WrapF (p0nFast W T) slow.run from
    funext (e64p0nFastFn_run W T slow slowName name)]
  exact e64p0Wrap_spec (fun _ hx hxa => p0nFast_spec hI hx hxa) hS

end Mathri.Exp2
