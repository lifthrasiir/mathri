/-
The class of a binary64 from its word `w` without the sign bit (`w mod 2^63`): a NaN above the
word of `∞`, an infinity at it, finite below it, and a zero at `0`.
-/
module

public import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Above the word of `∞` (without the sign bit), a NaN. -/
private theorem nan_of_word {x : Binary64} (h : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ExecFloat.Binary.isNaN x = true := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hn : ExecFloat.Binary.isNaN x = m.isNaN := by rw [← hm]; rfl
  obtain ⟨-, hE, hF⟩ := fields_of_word m
  have hlt := toNatBits_lt64 x
  have he : m.expField = 2047 := by rw [hE, ← hb]; omega
  have hf : m.fracField ≠ 0 := by rw [hF, ← hb]; omega
  have henc : fmt.encoding = .ieee := by decide
  have h2047 : fmt.expAllOnesNat = 2047 := by decide
  rw [hn]
  simp [Model.isNaN, henc, Model.IEEE.isNaN, h2047, he, hf]

theorem nan_not_fin {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := by
  intro hf
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
  exact Bool.false_ne_true (this.symm.trans hf)

theorem not_nan_of_fin {x : Binary64} (h : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.isNaN x = false := by
  cases hn : ExecFloat.Binary.isNaN x
  · rfl
  · exact absurd h (nan_not_fin hn)

theorem word_not_nan {x : Binary64} (h : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x7ff0000000000000 := by
  by_contra hc; push Not at hc
  rw [nan_of_word hc] at h; exact Bool.noConfusion h

theorem word_inf {x : Binary64} (hf : ExecFloat.Binary.isFinite x = false)
    (hn : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by
  have h1 := word_not_nan hn
  have h2 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; rw [(fin_iff_word64 x).2 h] at hf; exact Bool.noConfusion hf
  have := toNatBits_lt64 x
  omega

theorem word_fin {x : Binary64} (hf : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
  have h := (fin_iff_word64 x).1 hf
  have := toNatBits_lt64 x
  omega

theorem word_zero {x : Binary64} (hf : ExecFloat.Binary.isFinite x = true) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
  obtain ⟨-, -, hnz, -⟩ := val_word_sign x hf
  by_contra h; exact hnz h h0

theorem word_nonzero {x : Binary64} (hf : ExecFloat.Binary.isFinite x = true) (h0 : val x ≠ 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
  obtain ⟨-, -, -, hz⟩ := val_word_sign x hf
  exact fun h => h0 (hz h)

/-- The converses: below the word of `∞` finite, at it an infinity. -/
theorem fin_of_magword {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000) :
    ExecFloat.Binary.isFinite x = true :=
  (fin_iff_word64 x).2 (by have := toNatBits_lt64 x; omega)

theorem inf_of_magword {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000) :
    ExecFloat.Binary.isFinite x = false ∧ ExecFloat.Binary.isNaN x = false := by
  have h1 : ExecFloat.Binary.isFinite x = false := by
    cases hf : ExecFloat.Binary.isFinite x
    · rfl
    · have := word_fin hf; omega
  refine ⟨h1, ?_⟩
  have := toNatBits_lt64 x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
      ExecFloat.Binary.toNatBits x = 0xfff0000000000000) with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide

theorem zero_of_magword {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) :
    ExecFloat.Binary.isFinite x = true ∧ val x = 0 := by
  have hf := fin_of_magword (x := x) (by omega)
  exact ⟨hf, (val_word_sign x hf).2.2.2 h⟩

end Mathri.F64
