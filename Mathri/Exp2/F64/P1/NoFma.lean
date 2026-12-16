/-
The binary64 `exp2_p1` without FMA (`Mathri.Exp2.e64p1nFn`) against its promise: within 2 ulp.

On `|x| < 1012` (read off the word, which also excludes NaN and ±∞) the fast path is within 2 ulp
(`p1nFast_spec`). Elsewhere the result is the slow program's, which keeps the ends of
`Exp2SpecEnds64` and is within 1 ulp: `p0` without FMA (`Mathri.Exp2.e64nFn_spec`).
-/
module

public import Mathri.Exp2.F64.P1.NoFma.Kernel
public import Mathri.Exp2.F64.P1.Spec

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **Within 2 ulp**, with no axiom, for a faithful slow program. -/
theorem e64p1nFn_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P1Inst W T c1 c2 c3 c4) {slow : Fn1D} (hS : Exp2Spec64 slow.run 0) (name : String) :
    Exp2Spec64 (e64p1nFn W T slow name).run 1 := by
  rw [show (e64p1nFn W T slow name).run = e64p1nF W T slow.run from
    funext (e64p1nFn_run W T slow name)]
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hS
  -- off the fast path, the slow program
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 1012) → e64p1nF W T slow.run x = slow.run x := by
    intro x hx
    unfold e64p1nF
    rw [ite_eq_right_iff.2 (fun h => absurd (p1_cond h) hx)]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wP1.toNat
    · have he : e64p1nF W T slow.run x = p1nFast W T x := by unfold e64p1nF; rw [ite_eq_left hc]
      rw [he, zpow_one]
      exact p1nFast_spec hI hx (p1_cond hc).2
    · have he : e64p1nF W T slow.run x = slow.run x := by unfold e64p1nF; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx h1024
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((2 : ℝ) ^ val x))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h])]
    exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h])]
    exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

end Mathri.Exp2
