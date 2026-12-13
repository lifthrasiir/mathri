/-
The correctly rounded binary64 `sin` with the accurate path only: NaN for NaN and infinities, `x`
itself below `2^-26` (where `RN(sin x) = x`, `roundAt_sin_tiny64`), and the accurate path
(`accIR`, `RN(sin x)` by `accIR_eval`) everywhere else. It meets `SinSpec64CR`.
-/
import Mathri.Sin.F64.CR.LinAcc
import Mathri.Sin.F64.CR.Tiny
import Mathri.F64.Word
import Mathri.Sin.F64.PHR
import Mathri.Sin.Spec

namespace Mathri.Sin

open Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- The whole program around an accurate path `acc`, whose context holds the word of `x`, its
magnitude part and `x`. -/
def c64IRG (acc : Exp [.u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.let_ (.bits64 (v# 1))
    (.ite (.ult (v# 1) (.word (0x7ff0000000000000#64)))
      (.ite (.ult (v# 1) (.word (0x3e50000000000000#64)))
        (.flag .underflow (v# 2) (v# 2))
        acc)
      (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64))))))

/-- The function around an accurate path. -/
def c64FnG (name : String) (acc : Exp [.u64, .u64, .f64] .f64) : Fn1D := ⟨name, c64IRG acc⟩

set_option compiler.extract_closed false in
/-- The function. -/
def c64Fn (name : String) : Fn1D := c64FnG name (accCall _)

theorem c64FnG_run (name : String) (acc : Exp [.u64, .u64, .f64] .f64) (x : Binary64) :
    (c64FnG name acc).run x =
      let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let a := w &&& 0x7fffffffffffffff#64
      if a.toNat < (0x7ff0000000000000#64).toNat then
        if a.toNat < (0x3e50000000000000#64).toNat then x
        else acc.eval (.cons w (.cons a (.cons x .nil)))
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold c64FnG Fn1D.run Exp.eval c64IRG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

/-- The magnitude bits of a word. -/
theorem c64_hax (x : Binary64) : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]

set_option maxRecDepth 10000 in
/-- A finite input either is returned as it is, where `RN(sin x) = x`, or goes through the accurate
path (`AccNear`, no axiom). -/
theorem c64Fn_fin (name : String) (x : Binary64) (hx : Fin64 x) :
    ((c64Fn name).run x = x ∧ Model.roundAt fmt (Real.sin (val x)) = val x) ∨
      (1 / 2 ^ 26 ≤ |val x| ∧ AccNear x ((c64Fn name).run x)) := by
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  rw [c64Fn, c64FnG_run]
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  simp only
  rw [c64_hax, c1, c2]
  simp only [hf1, ↓reduceIte]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
  · simp only [ht, ↓reduceIte]
    refine Or.inl ⟨by trivial, ?_⟩
    by_cases h0 : val x = 0
    · rw [h0, Real.sin_zero, Model.roundAt_zero]
    have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
    rw [e26] at this
    exact roundAt_sin_tiny64 (onGrid_val hx) h0 this
  · simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    exact Or.inr ⟨hlo, accCall_near _ _ (word_cons_zero _ _) hx hlo⟩

set_option maxRecDepth 10000 in
/-- NaN and infinities give a NaN. -/
theorem c64Fn_nan (name : String) : ∀ x : Binary64, ¬ Fin64 x → ExecFloat.Binary.isNaN ((c64Fn name).run x) = true := by
  intro x hx
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hx ((fin_iff_word64 x).2 h)
  rw [c64Fn, c64FnG_run]
  have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
    have := toNatBits_lt64 x; omega
  simp only
  rw [c64_hax, c1]
  simp only [hf1, ↓reduceIte]
  decide

set_option maxRecDepth 10000 in
/-- Signed zeros are returned as they are. -/
theorem c64Fn_zero (name : String) : ∀ x : Binary64, Fin64 x → val x = 0 → (c64Fn name).run x = x := by
  intro x hx h0
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  rw [c64Fn, c64FnG_run]
  have hfw := (fin_iff_word64 x).1 hx
  have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
    by_contra hc
    have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [h0, abs_zero] at this
    have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
    linarith
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
    have := toNatBits_lt64 x; omega
  simp only
  rw [c64_hax, c1, c2]
  simp only [hf1, ht, ↓reduceIte]

set_option maxRecDepth 10000 in
/-- **The correctly rounded binary64 `sin`** (accurate path only). -/
theorem c64Fn_spec (name : String) : SinSpec64CR (c64Fn name).run := by
  refine ⟨fun x hx => ?_, c64Fn_nan name, c64Fn_zero name⟩
  rcases c64Fn_fin name x hx with ⟨h1, h2⟩ | ⟨hlo, hf, v, hv, he⟩
  · rw [h1]; exact ⟨hx, h2.symm⟩
  · exact ⟨hf, he.trans (rn_of_near hx hlo hv)⟩

end Mathri.Sin
