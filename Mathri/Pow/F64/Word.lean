/-
`pow`'s reading of the exponent's word: on a finite `y ≠ 0`, `yIntD` tells whether `y` is an
integer and `yOddD` whether it is an odd integer (`isInt_valD_iff`, `isOddInt_valD_iff`), as
`Mathri.Pow.yIntW` and `yOddW` do for binary32.

With `ay` the magnitude word, `be = ay / 2^52` and `f = ay mod 2^52`: below `be = 1023`, `|y| < 1`;
from it, `|y| = M·2^(be - 1075)` with `M = 2^52 + f`.
-/
module

public import Mathri.Pow.F64.Fn
public import Mathri.Pow.F32.Word
public import Mathri.F64.Bits
public import Mathri.F64.Sign
public import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats

/-! ## The word -/

set_option maxRecDepth 8000 in
/-- The value of a finite nonzero `y` from its magnitude word `a`: `|y| < 1` when `a < 1023·2^52`,
else `|y| = (2^52 + a mod 2^52)·2^(a/2^52 - 1075)`. -/
theorem abs_val_wordD {y : Binary64} (hf : Fin64 y) :
    let a := ExecFloat.Binary.toNatBits y % 2 ^ 63
    (a < 1023 * 2 ^ 52 → |val y| < 1) ∧
      (1023 * 2 ^ 52 ≤ a → |val y| = ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((a / 2 ^ 52 : ℕ) - 1075 : ℤ)) := by
  intro a
  have hlt : ExecFloat.Binary.toNatBits y < 2 ^ 64 := toNatBits_lt64 y
  constructor
  · intro ha
    by_cases he : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 = 0
    · -- subnormal: below 2^-1022
      have := abs_val_lt_of_word (x := y) (by omega)
      exact this.trans (zpow_lt_one_of_neg₀ (by norm_num) (by norm_num))
    · rw [val_of_word y hf he, abs_mul, abs_mul]
      have hs : |(if ExecFloat.Binary.toNatBits y / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
        split_ifs <;> simp
      rw [hs, one_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hE : ((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075 ≤ -53 := by omega
      have hM : ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
        have : 2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 < 2 ^ 53 := by omega
        exact_mod_cast this
      have h3 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) ≤
          2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hE
      have h4 : ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) *
            2 ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) ≤
          ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) <
          2 ^ 53 * 2 ^ (-53 : ℤ) := mul_lt_mul_of_pos_right hM (by positivity)
      have h6 : (2 : ℝ) ^ 53 * 2 ^ (-53 : ℤ) = 1 := by norm_num
      exact lt_of_le_of_lt h4 (h5.trans_eq h6)
  · intro ha
    have he : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≠ 0 := by omega
    rw [val_of_word y hf he, abs_mul, abs_mul]
    have hs : |(if ExecFloat.Binary.toNatBits y / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    rw [hs, one_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have h1 : ExecFloat.Binary.toNatBits y % 2 ^ 52 = a % 2 ^ 52 := by omega
    have h2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 = a / 2 ^ 52 := by
      have : a < 2047 * 2 ^ 52 + 2 ^ 52 := by omega
      omega
    rw [h1, h2]


private theorem beD_nat (ay : BitVec 64) : (ay >>> 52).toNat = ay.toNat / 2 ^ 52 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem yShiftD_nat (ay : BitVec 64) (h1 : ay.toNat / 2 ^ 52 ≤ 1075) (h2 : 1012 ≤ ay.toNat / 2 ^ 52) :
    (yShiftD ay).toNat % 64 = 1075 - ay.toNat / 2 ^ 52 := by
  have hlt := ay.isLt
  unfold yShiftD
  rw [BitVec.toNat_and, BitVec.toNat_sub, beD_nat]
  rw [show (63#64).toNat = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (1075#64).toNat = 1075 by rfl]
  have : ay.toNat / 2 ^ 52 < 2 ^ 64 := by omega
  rw [show 2 ^ 64 - ay.toNat / 2 ^ 52 + 1075 = (1075 - ay.toNat / 2 ^ 52) + 2 ^ 64 by omega,
    Nat.add_mod_right]
  omega

/-- The low `s` bits, `s = 1075 - be` with `be` the biased exponent. -/
private theorem yFracZeroD_iff (ay : BitVec 64) (h1 : ay.toNat / 2 ^ 52 ≤ 1075) (h2 : 1022 < ay.toNat / 2 ^ 52) :
    yFracZeroD ay = true ↔ ay.toNat % 2 ^ (1075 - ay.toNat / 2 ^ 52) = 0 := by
  have hs := yShiftD_nat ay h1 (by omega)
  unfold yFracZeroD
  rw [hs, decide_eq_true_iff]
  set k := 1075 - ay.toNat / 2 ^ 52 with hk
  have hk52 : k ≤ 52 := by omega
  have hp : (1#64 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 by rfl, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hm : ((1#64 <<< k) - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, hp, show (1#64).toNat = 1 by rfl]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  rw [← BitVec.toNat_inj, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The tests of the word, in numbers: `be = a / 2^52`, `s = 1075 - be`. -/
private theorem yIntD_nat (ay : BitVec 64) :
    yIntD ay = true ↔ (1074 < ay.toNat / 2 ^ 52 ∨
      (1022 < ay.toNat / 2 ^ 52 ∧ ay.toNat % 2 ^ (1075 - ay.toNat / 2 ^ 52) = 0)) := by
  unfold yIntD
  rw [beD_nat, show (1074#64).toNat = 1074 by rfl, show (1022#64).toNat = 1022 by rfl]
  by_cases h1 : 1074 < ay.toNat / 2 ^ 52
  · simp only [h1, decide_true, ite_true, true_or]
  · by_cases h2 : 1022 < ay.toNat / 2 ^ 52
    · simp only [h1, h2, decide_false, decide_true, ite_true, Bool.false_eq_true, ite_false,
        false_or, true_and]
      exact yFracZeroD_iff ay (by omega) h2
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false, false_or, false_and]

private theorem yOddD_nat (ay : BitVec 64) :
    yOddD ay = true ↔ (ay.toNat / 2 ^ 52 < 1076 ∧ 1022 < ay.toNat / 2 ^ 52 ∧
      ay.toNat % 2 ^ (1075 - ay.toNat / 2 ^ 52) = 0 ∧
      ay.toNat / 2 ^ (1075 - ay.toNat / 2 ^ 52) % 2 = 1) := by
  unfold yOddD
  rw [beD_nat, show (1076#64).toNat = 1076 by rfl, show (1022#64).toNat = 1022 by rfl]
  by_cases h1 : ay.toNat / 2 ^ 52 < 1076
  · by_cases h2 : 1022 < ay.toNat / 2 ^ 52
    · simp only [h1, h2, decide_true, ite_true, true_and]
      have hfz := yFracZeroD_iff ay (by omega) h2
      have hs := yShiftD_nat ay (by omega) (by omega)
      by_cases h4 : yFracZeroD ay = true
      · simp only [h4, ite_true, decide_eq_true_iff]
        have hsh : ((ay >>> ((yShiftD ay).toNat % 64)) &&& 1#64).toNat =
            ay.toNat / 2 ^ (1075 - ay.toNat / 2 ^ 52) % 2 := by
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hs, Nat.shiftRight_eq_div_pow,
            show (1#64).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        rw [← BitVec.toNat_inj, hsh, show (1#64).toNat = 1 by rfl]
        exact ⟨fun h => ⟨hfz.1 h4, h⟩, fun h => h.2⟩
      · simp only [h4, Bool.false_eq_true, ite_false, false_iff]
        intro h; exact h4 (hfz.2 h.1)
    · simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false,
        false_and, and_false]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, false_and]


private theorem mantD_mod (a s : ℕ) (hs : s ≤ 52) : (2 ^ 52 + a % 2 ^ 52) % 2 ^ s = a % 2 ^ s := by
  have hd : 2 ^ s ∣ 2 ^ 52 := Nat.pow_dvd_pow 2 hs
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, Nat.mod_mod_of_dvd _ hd]

/-- Below bit 52, a bit of `2^52 + (a mod 2^52)` is that of `a`. -/
private theorem mantD_div_parity (a k : ℕ) (hk : k < 52) :
    (2 ^ 52 + a % 2 ^ 52) / 2 ^ k % 2 = a / 2 ^ k % 2 := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have e : 2 ^ 52 = 2 ^ k * 2 ^ (52 - k) := by rw [← pow_add]; congr 1; omega
  have ev : 2 ^ (52 - k) % 2 = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, 52 - k = j + 1 := ⟨51 - k, by omega⟩
    rw [hj, pow_succ, Nat.mul_mod_left]
  have h1 : (2 ^ 52 + a % 2 ^ 52) / 2 ^ k = 2 ^ (52 - k) + a % 2 ^ 52 / 2 ^ k := by
    rw [e, Nat.mul_add_div hp]
  have h2 : a / 2 ^ k = 2 ^ (52 - k) * (a / 2 ^ 52) + a % 2 ^ 52 / 2 ^ k := by
    conv_lhs => rw [← Nat.div_add_mod a (2 ^ 52)]
    rw [e, mul_comm (2 ^ k * 2 ^ (52 - k)), ← mul_assoc, mul_comm _ (2 ^ k), mul_assoc,
      Nat.mul_add_div hp, mul_comm]
  rw [h1, h2, Nat.add_mod, ev, Nat.add_mod (2 ^ (52 - k) * _), Nat.mul_mod, ev]
  simp

theorem isInt_valD_iff {y : Binary64} (hf : Fin64 y) (h0 : val y ≠ 0) (ay : BitVec 64)
    (ha : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63) :
    yIntD ay = true ↔ IsInt (val y) := by
  rw [yIntD_nat, ← isInt_abs]
  obtain ⟨hlo, hhi⟩ := abs_val_wordD hf
  rw [← ha] at hlo hhi
  have hn : ExecFloat.Binary.toNatBits y % 2 ^ 63 ≠ 0 := by
    obtain ⟨-, -, -, hz⟩ := val_word_sign y hf
    exact fun h => h0 (hz h)
  by_cases h1023 : ay.toNat < 1023 * 2 ^ 52
  · have h1 := hlo h1023
    have hpos : 0 < |val y| := abs_pos.2 h0
    constructor
    · intro h; omega
    · rintro ⟨n, hn'⟩
      rw [hn'] at h1 hpos
      have : n < 1 := by exact_mod_cast h1
      have : 0 < n := by exact_mod_cast hpos
      omega
  · have hv := hhi (not_lt.1 h1023)
    rw [hv]
    have hbe : 1023 ≤ ay.toNat / 2 ^ 52 := by omega
    by_cases h1075 : 1075 ≤ ay.toNat / 2 ^ 52
    · have : ((ay.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) = ((ay.toNat / 2 ^ 52 - 1075 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
      exact ⟨fun _ => isInt_mul_pow _ _, fun _ => by omega⟩
    · set k := 1075 - ay.toNat / 2 ^ 52 with hk
      have : ((ay.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) = -(k : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast, ← div_eq_mul_inv, isInt_div_pow, mantD_mod _ _ (by omega)]
      constructor
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact h
      · intro h; exact .inr ⟨by omega, h⟩

theorem isOddInt_valD_iff {y : Binary64} (hf : Fin64 y) (h0 : val y ≠ 0) (ay : BitVec 64)
    (ha : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63) :
    yOddD ay = true ↔ IsOddInt (val y) := by
  rw [yOddD_nat, ← isOddInt_abs]
  obtain ⟨hlo, hhi⟩ := abs_val_wordD hf
  rw [← ha] at hlo hhi
  by_cases h1023 : ay.toNat < 1023 * 2 ^ 52
  · have h1 := hlo h1023
    have hpos : 0 < |val y| := abs_pos.2 h0
    constructor
    · intro h; omega
    · rintro ⟨n, hn'⟩
      rw [hn'] at h1 hpos
      have : 2 * n + 1 < 1 := by exact_mod_cast h1
      have : 0 < 2 * n + 1 := by exact_mod_cast hpos
      omega
  · have hv := hhi (not_lt.1 h1023)
    rw [hv]
    have hbe : 1023 ≤ ay.toNat / 2 ^ 52 := by omega
    by_cases h1076 : 1076 ≤ ay.toNat / 2 ^ 52
    · have : ((ay.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) = ((ay.toNat / 2 ^ 52 - 1075 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
      exact ⟨fun h => by omega, fun h => absurd h (not_isOddInt_mul_pow _ _ (by omega))⟩
    · set k := 1075 - ay.toNat / 2 ^ 52 with hk
      have : ((ay.toNat / 2 ^ 52 : ℕ) - 1075 : ℤ) = -(k : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast, ← div_eq_mul_inv, isOddInt_div_pow,
        mantD_mod _ _ (by omega)]
      have hlt := ay.isLt
      have hpar : (2 ^ 52 + ay.toNat % 2 ^ 52) / 2 ^ k % 2 = ay.toNat / 2 ^ k % 2 := by
        by_cases hk52 : k = 52
        · -- `be = 1023`, odd
          have h1023' : ay.toNat / 2 ^ 52 = 1023 := by omega
          rw [hk52]
          have : (2 ^ 52 + ay.toNat % 2 ^ 52) / 2 ^ 52 = 1 := by omega
          omega
        · exact mantD_div_parity _ _ (by omega)
      rw [hpar]
      constructor
      · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h1, h2⟩

end Mathri.Pow
