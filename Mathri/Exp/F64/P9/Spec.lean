/-
The binary64 `exp_p9` (`Mathri.Exp.efP9Fn`) against its promise: within `2^9` ulp.

On `|x| < 700` (read off the word, which also excludes NaN and ±∞) the fast path is within `2^9`
ulp (`efP9Fast_spec`). Elsewhere the result is `p0`'s, which keeps the ends of `ExpSpecEnds64` and is
within 1 ulp (`efF64_spec`).
-/
module

public import Mathri.Exp.F64.P9.Kernel
public import Mathri.Exp.F64.Spec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem wordAbs_p9E : wordAbs 0x4085e00000000000 = 700 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- Below the word of `700`, `x` is finite and `|x| < 700`. -/
private theorem efP9_cond {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wP1E.toNat) : Fin64 x ∧ |val x| < 700 := by
  rw [word64_abs_toNat, show wP1E.toNat = 0x4085e00000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4085e00000000000) (by norm_num)).1 h
  rwa [wordAbs_p9E] at this

/-- **Within `2^9` ulp**, with no axiom. -/
theorem efP9Fn_spec {V : Ef64P9Words} {inv : ℚ} {M : ℕ} {c2 c3 : ℚ}
    (hI : Ef64P9Inst V inv M c2 c3) (name : String) : ExpSpec64 (efP9Fn V name).run 9 := by
  rw [show (efP9Fn V name).run = efP9F V from funext (efP9Fn_run V name)]
  obtain ⟨inv0, M0, l2l0, c4, hI0⟩ := hI.p0
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := efF64_spec hI0
  have hL1 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  -- off the fast path, `p0`
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 700) → efP9F V x = efF64 V.E x := by
    intro x hx
    unfold efP9F
    rw [ite_eq_right_iff.2 (fun h => absurd (efP9_cond h) hx)]
  refine ⟨fun x hx hX => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wP1E.toNat
    · have he : efP9F V x = efP9Fast V x := by unfold efP9F; rw [ite_eq_left hc]
      rw [he, show ((2 : ℝ) ^ (9 : ℤ)) = 2 ^ 9 by norm_num]
      exact efP9Fast_spec hI hx (efP9_cond hc).2
    · have he : efP9F V x = efF64 V.E x := by unfold efP9F; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx hX
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (Real.exp (val x)))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (9 : ℤ) := by norm_num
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
