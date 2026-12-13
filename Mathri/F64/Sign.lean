/-
The sign and the zeros of a finite binary64, read off its word: the sign bit gives the sign of the
value, and the value is zero exactly when the word without its sign bit is.
-/
module

public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

set_option maxRecDepth 4000 in
/-- A finite value is its sign times a magnitude, positive unless both fields are zero. -/
private theorem model_toReal_sign (x : Model fmt) (hfin : x.isFinite = true) :
    ∃ M : ℝ, x.toReal = (if x.signBit then -1 else 1) * M ∧ 0 ≤ M ∧
      (x.expField ≠ 0 ∨ x.fracField ≠ 0 → 0 < M) ∧ (x.expField = 0 → x.fracField = 0 → M = 0) := by
  by_cases he : x.expField = 0
  · have h255 : fmt.expAllOnesNat = 2047 := by decide
    have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -1074 := by decide
    refine ⟨(x.fracField : ℝ) * 2 ^ (-1074 : ℤ), ?_, by positivity, fun h => ?_,
      fun _ h => by simp [h]⟩
    · rw [Model.toReal_eq, Model.toDyadic?]
      simp only [fmt_ieee, ↓reduceIte]
      rw [Model.ieeeToDyadic?]
      have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
        simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h255, he]; simp
      rw [hc]
      simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
      cases hz : (x.fracField == 0)
      · simp only [Bool.false_eq_true, ite_false]
        rw [Model.Dyadic.toReal_mk]
        simp only [bpow, binaryRadix, Radix.toReal]
        push_cast; ring
      · simp only [ite_true]
        rw [Model.Dyadic.toReal_mk]
        have : x.fracField = 0 := by simpa using hz
        simp [this]
    · have hf : x.fracField ≠ 0 := h.resolve_left (by simpa using he)
      have : (0 : ℝ) < x.fracField := by exact_mod_cast Nat.pos_of_ne_zero hf
      positivity
  · refine ⟨((2 ^ 52 + x.fracField : ℕ) : ℝ) * (2 : ℝ) ^ ((x.expField : ℤ) - 1075), ?_,
      by positivity, fun _ => by positivity, fun h => absurd h he⟩
    rw [model_toReal_normal x hfin he, mul_assoc]

/-- The sign and the zeros of a finite binary64, from its word. -/
theorem val_word_sign (x : Binary64) (hfin : ExecFloat.Binary.isFinite x = true) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 ≤ val x) ∧
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → val x ≤ 0) ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 → val x ≠ 0) ∧
      (ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 → val x = 0) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hv : val x = m.toReal := by rw [← hm]; rfl
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have hlt : m.bits.toNat < 2 ^ 64 := m.bits.isLt
  obtain ⟨hs, hE, hF⟩ := fields_of_word m
  obtain ⟨M, hM, hM0, hMp, hMz⟩ := model_toReal_sign m hfin'
  rw [hb, hv, hM]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : m.signBit = false := by rw [hs]; simp only [decide_eq_false_iff_not]; omega
    simp only [this, Bool.false_eq_true, ite_false, one_mul]; exact hM0
  · have : m.signBit = true := by rw [hs]; simp only [decide_eq_true_eq]; omega
    simp only [this, ite_true]; linarith
  · have hp : 0 < M := hMp (by rw [hE, hF]; omega)
    split_ifs <;> intro h0 <;> linarith
  · rw [hMz (by rw [hE]; omega) (by rw [hF]; omega), mul_zero]

end Mathri.F64
