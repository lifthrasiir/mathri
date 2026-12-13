/-
The class of a binary32 from its word `w` without the sign bit (`w mod 2^31`): a NaN above the
word of `∞`, an infinity at it, finite below it, and a zero at `0`.
-/
module

public import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Above the word of `∞` (without the sign bit), a NaN. -/
theorem nan_of_word {x : Binary32} (h : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    ExecFloat.Binary.isNaN x = true := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hn : ExecFloat.Binary.isNaN x = m.isNaN := by rw [← hm]; rfl
  obtain ⟨-, hE, hF⟩ := fields_of_word m
  have hlt := bits32_lt x
  have he : m.expField = 255 := by rw [hE, ← hb]; omega
  have hf : m.fracField ≠ 0 := by rw [hF, ← hb]; omega
  have henc : fmt.encoding = .ieee := by decide
  have h255 : fmt.expAllOnesNat = 255 := by decide
  rw [hn]
  simp [Model.isNaN, henc, Model.IEEE.isNaN, h255, he, hf]

theorem nan_not_fin {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin32 x := by
  intro hf
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
  exact Bool.false_ne_true (this.symm.trans hf)

theorem not_nan_of_fin {x : Binary32} (h : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.isNaN x = false := by
  cases hn : ExecFloat.Binary.isNaN x
  · rfl
  · exact absurd h (nan_not_fin hn)

theorem word_not_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x7f800000 := by
  by_contra hc; push Not at hc
  rw [nan_of_word hc] at h; exact Bool.noConfusion h

theorem word_inf {x : Binary32} (hf : ExecFloat.Binary.isFinite x = false)
    (hn : ExecFloat.Binary.isNaN x = false) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by
  have h1 := word_not_nan hn
  have h2 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; rw [(fin_iff_word x).2 h] at hf; exact Bool.noConfusion hf
  have := bits32_lt x
  omega

theorem word_fin {x : Binary32} (hf : ExecFloat.Binary.isFinite x = true) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have h := (fin_iff_word x).1 hf
  have := bits32_lt x
  omega

theorem word_zero {x : Binary32} (hf : ExecFloat.Binary.isFinite x = true) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  obtain ⟨-, -, hnz, -⟩ := val_word_sign x hf
  by_contra h; exact hnz h h0

theorem word_nonzero {x : Binary32} (hf : ExecFloat.Binary.isFinite x = true) (h0 : val x ≠ 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
  obtain ⟨-, -, -, hz⟩ := val_word_sign x hf
  exact fun h => h0 (hz h)

/-- The converses: below the word of `∞` finite, at it an infinity. -/
theorem fin_of_magword {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    ExecFloat.Binary.isFinite x = true :=
  (fin_iff_word x).2 (by have := bits32_lt x; omega)

theorem inf_of_magword {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000) :
    ExecFloat.Binary.isFinite x = false ∧ ExecFloat.Binary.isNaN x = false := by
  have h1 : ExecFloat.Binary.isFinite x = false := by
    cases hf : ExecFloat.Binary.isFinite x
    · rfl
    · have := word_fin hf; omega
  refine ⟨h1, ?_⟩
  have := bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
      ExecFloat.Binary.toNatBits x = 0xff800000) with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide

theorem zero_of_magword {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0) :
    ExecFloat.Binary.isFinite x = true ∧ val x = 0 := by
  have hf := fin_of_magword (x := x) (by omega)
  exact ⟨hf, (val_word_sign x hf).2.2.2 h⟩

end Mathri.F32
