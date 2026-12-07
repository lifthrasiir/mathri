/-
What the faithful binary64 `sin` reads off the word of `x` instead of comparing doubles (MathriIR
has no binary64 comparison): finiteness, the binades of `|x|` and the sign.
-/
import Mathri.F64.Bits
import Mathri.Sin.F64.PHR

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem toNatBits_lt64 (x : Binary64) : ExecFloat.Binary.toNatBits x < 2 ^ 64 :=
  (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

/-- A word is finite exactly when its exponent field is not all ones. -/
theorem fin_iff_word64 (x : Binary64) :
    ExecFloat.Binary.isFinite x = true ↔ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 2047 := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hf : ExecFloat.Binary.isFinite x = m.isFinite := by rw [← hm]; rfl
  have henc : fmt.encoding = .ieee := by decide
  have h2047 : (2 : ℕ) ^ fmt.expWidth - 1 = 2047 := by decide
  rw [hf, hb, ← (fields_of_word m).2.1]
  simp [Model.isFinite, henc, Model.IEEE.isFinite, FloatFormat.expAllOnesNat, h2047]

set_option maxRecDepth 10000 in
/-- Below the binade `T` of the exponent field: `|x| < 2^(T-1023)`. -/
theorem abs_lt_of_word {x : Binary64} (hx : Fin64 x) {T : ℕ} (hT : 1 ≤ T)
    (h : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 < T) : |val x| < 2 ^ ((T : ℤ) - 1023) := by
  by_cases h0 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0
  · have hE := (fields_of_word (ExecFloat.Binary.toModel x)).2.1
    have h' := model_abs_toReal_lt_of_expField_eq_zero _ (by rw [hE]; exact h0)
    have h'' : |val x| < 2 ^ (-1022 : ℤ) := h'
    exact h''.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  rw [val_of_word x hx h0, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul]
  have hm : ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    have : ExecFloat.Binary.toNatBits x % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    exact_mod_cast (by omega : 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 < 2 ^ 53)
  generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at h h0 ⊢
  calc ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075)
      < 2 ^ 53 * 2 ^ ((E : ℤ) - 1075) := mul_lt_mul_of_pos_right hm (two_zpow_pos _)
    _ = 2 ^ ((E : ℤ) - 1022) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    _ ≤ 2 ^ ((T : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)

set_option maxRecDepth 10000 in
/-- At or above the binade `T ≥ 1`: `2^(T-1023) ≤ |x|`, and the word reads off the sign. -/
theorem le_abs_of_word {x : Binary64} (hx : Fin64 x) {T : ℕ} (hT : 1 ≤ T)
    (h : T ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048) :
    2 ^ ((T : ℤ) - 1023) ≤ |val x| ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 ≤ val x) ∧
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → val x ≤ 0) := by
  have h0 : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0 := by omega
  have hv := val_of_word x hx h0
  have hw := toNatBits_lt64 x
  have hp : (0 : ℝ) ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) *
      2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by positivity
  refine ⟨?_, fun hs => ?_, fun hs => ?_⟩
  · rw [hv, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
    have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    rw [hs, one_mul]
    have hm : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) := by
      push_cast; have : (0 : ℝ) ≤ (ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) := Nat.cast_nonneg _
      linarith
    generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at h h0 ⊢
    calc (2 : ℝ) ^ ((T : ℤ) - 1023) ≤ 2 ^ ((E : ℤ) - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 52 * 2 ^ ((E : ℤ) - 1075) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (two_zpow_pos _).le
  · have : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
    simp only [hv, this, ite_false, one_mul]; exact hp
  · have : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
    simp only [hv, this, ite_true]; linarith

/-- `ulp` does not see the sign. -/
theorem ulp_neg (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))

end Mathri.F64
