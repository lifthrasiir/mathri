/-
Comparing a finite binary32 with a positive normal constant through their words: the magnitude
grows with the word without its sign bit (`word_cmp32`), as for binary64 (`Mathri.F64.word_cmp`).
-/
module

public import Mathri.F32.Sign
public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The magnitude of a normal binary32 word without its sign: `(2^23 + f)·2^(E - 150)`. -/
noncomputable def wordAbs32 (a : ℕ) : ℝ :=
  ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150)

theorem wordAbs32_bounds (a : ℕ) :
    (2 : ℝ) ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 127) ≤ wordAbs32 a ∧
      wordAbs32 a < 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 126) := by
  unfold wordAbs32
  have hf : a % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have h1 : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg (a % 2 ^ 23) : (0 : ℝ) ≤ _)]
  have h2 : ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
    exact_mod_cast (by omega : 2 ^ 23 + a % 2 ^ 23 < 2 ^ 24)
  generalize ((a / 2 ^ 23 : ℕ) : ℤ) = E
  have hp := two_zpow_pos (E - 150)
  constructor
  · calc (2 : ℝ) ^ (E - 127) = 2 ^ 23 * 2 ^ (E - 150) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hp.le
  · calc _ < (2 : ℝ) ^ 24 * 2 ^ (E - 150) := mul_lt_mul_of_pos_right h2 hp
      _ = 2 ^ (E - 126) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring

private theorem wordAbs32_pos (a : ℕ) : 0 < wordAbs32 a :=
  (two_zpow_pos _).trans_le (wordAbs32_bounds a).1

theorem wordAbs32_lt {a c : ℕ} (h : a < c) : wordAbs32 a < wordAbs32 c := by
  by_cases hE : a / 2 ^ 23 < c / 2 ^ 23
  · refine (wordAbs32_bounds a).2.trans_le (le_trans ?_ (wordAbs32_bounds c).1)
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · have hE' : a / 2 ^ 23 = c / 2 ^ 23 := by omega
    unfold wordAbs32
    rw [hE']
    apply mul_lt_mul_of_pos_right _ (two_zpow_pos _)
    exact_mod_cast (by omega : 2 ^ 23 + a % 2 ^ 23 < 2 ^ 23 + c % 2 ^ 23)

theorem bits32_lt (x : Binary32) : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
  (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow

/-- The magnitude of a finite word with a nonzero exponent field. -/
theorem abs_val_word {x : Binary32} (hx : Fin32 x)
    (h0 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    |val x| = wordAbs32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
  have hw := bits32_lt x
  rw [val_of_word x hx (by omega), abs_mul, abs_mul]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul, Nat.abs_cast, abs_of_pos (two_zpow_pos _)]
  unfold wordAbs32
  have hE : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 := by omega
  have hF : ExecFloat.Binary.toNatBits x % 2 ^ 23 =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 := by omega
  rw [hE, hF]

set_option maxRecDepth 4000 in
/-- A finite word with a zero exponent field is below `2^-126`. -/
theorem abs_val_lt_of_word32 {x : Binary32} (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23) :
    |val x| < 2 ^ (-126 : ℤ) := by
  have hw := bits32_lt x
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have he0 : m.expField = 0 := by rw [(fields_of_word m).2.1, ← hb]; omega
  have hv : val x = m.toReal := by rw [← hm]; rfl
  rw [hv]; exact model_abs_toReal_lt_of_expField_eq_zero m he0

set_option maxRecDepth 4000 in
/-- The magnitude of a finite `x` against a positive normal constant `c`, through the words. -/
theorem word_cmp32 {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |val x| < wordAbs32 c) ∧
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 = c → |val x| = wordAbs32 c) ∧
    (c < ExecFloat.Binary.toNatBits x % 2 ^ 31 → wordAbs32 c < |val x|) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
    · refine (abs_val_lt_of_word32 h0).trans_le (le_trans ?_ (wordAbs32_bounds c).1)
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · rw [abs_val_word hx (by omega)]; exact wordAbs32_lt h
  · rw [abs_val_word hx (by omega), h]
  · rw [abs_val_word hx (by omega)]; exact wordAbs32_lt h

/-- Below a word `c`, the magnitude is at most that of the word `c - 1`. -/
theorem word_lt_le32 {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 < c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |val x| ≤ wordAbs32 (c - 1) := by
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) (c - 1) with h' | h'
  · exact ((word_cmp32 hx (by omega)).1 h').le
  · exact ((word_cmp32 hx (by omega)).2.1 (by omega)).le

end Mathri.F32
