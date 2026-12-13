/-
The binary64 `exp2_p1` (`Mathri.Exp2.e64p1Fn`) against its promise: within 2 ulp.

On `|x| < 1012` (read off the word, which also excludes NaN and ±∞) the fast path is within 2 ulp
(`p1Fast_spec`). Elsewhere the result is `p0`'s, which keeps the ends of `Exp2SpecEnds64` and is
within 1 ulp (`e64F_spec`).
-/
module

public import Mathri.Exp2.F64.P1.Kernel
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem wordAbs_p1 : wordAbs 0x408fa00000000000 = 1012 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- Below the word of `1012`, `x` is finite and `|x| < 1012`. -/
private theorem p1_cond {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wP1.toNat) : Fin64 x ∧ |val x| < 1012 := by
  rw [word64_abs_toNat, show wP1.toNat = 0x408fa00000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x408fa00000000000) (by norm_num)).1 h
  rwa [wordAbs_p1] at this

/-- **Within 2 ulp**, with no axiom. -/
theorem e64p1Fn_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hK : E64KerSpec W) (hI : P1Inst W T c1 c2 c3 c4) (name : String) :
    Exp2Spec64 (e64p1Fn W T name).run 1 := by
  rw [show (e64p1Fn W T name).run = e64p1F W T from funext (e64p1Fn_run W T name)]
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := e64F_spec hK
  -- off the fast path, `p0`
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 1012) → e64p1F W T x = e64F W x := by
    intro x hx
    unfold e64p1F
    rw [ite_eq_right_iff.2 (fun h => absurd (p1_cond h) hx)]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wP1.toNat
    · have he : e64p1F W T x = p1Fast W T x := by unfold e64p1F; rw [ite_eq_left hc]
      rw [he, zpow_one]
      exact p1Fast_spec hI hx (p1_cond hc).2
    · have he : e64p1F W T x = e64F W x := by unfold e64p1F; rw [ite_eq_right hc]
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
