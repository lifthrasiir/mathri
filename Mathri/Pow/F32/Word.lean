/-
`powf`'s reading of the exponent's word: on a finite `y ≠ 0`, `yIntW` tells whether `y` is an
integer and `yOddW` whether it is an odd integer (`yIntW_iff`, `yOddW_iff`).

With `ay` the magnitude word, `be = ay / 2^23` and `f = ay mod 2^23`: below `be = 127`, `|y| < 1`;
from it, `|y| = M·2^(be - 150)` with `M = 2^23 + f`, an integer when `be ≥ 150` or `2^(150 - be)`
divides `M` (its low bits, which are those of `ay`), and odd when moreover `be ≤ 150` and
`M / 2^(150 - be)` is odd (bit `150 - be` of `ay`; at `be = 127`, the exponent's own low bit).
-/
module

public import Mathri.Pow.F32.Fn
public import Mathri.Pow.Spec
public import Mathri.F32.Bits
import Mathri.F32.Sign
public import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Pow

open FloatLib.Floats

/-! ## Integers among the reals `M·2^-s` -/

private theorem isInt_neg {r : ℝ} : IsInt (-r) ↔ IsInt r :=
  ⟨fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩, fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩⟩

private theorem isOddInt_neg {r : ℝ} : IsOddInt (-r) ↔ IsOddInt r :=
  ⟨fun ⟨n, h⟩ => ⟨-n - 1, by push_cast; linarith⟩, fun ⟨n, h⟩ => ⟨-n - 1, by push_cast; linarith⟩⟩

private theorem isOddInt_isInt {r : ℝ} (h : IsOddInt r) : IsInt r :=
  let ⟨n, hn⟩ := h; ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩

/-- `M·2^e` for `e ≥ 0` is an integer. -/
theorem isInt_mul_pow (M : ℕ) (e : ℕ) : IsInt ((M : ℝ) * 2 ^ e) :=
  ⟨M * 2 ^ e, by push_cast; ring⟩

/-- `M/2^s` is an integer iff `2^s ∣ M`, and an odd one iff moreover the quotient is odd. -/
theorem isInt_div_pow (M s : ℕ) : IsInt ((M : ℝ) / 2 ^ s) ↔ M % 2 ^ s = 0 := by
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  constructor
  · rintro ⟨n, hn⟩
    have h : (M : ℝ) = n * 2 ^ s := by rw [div_eq_iff h2.ne'] at hn; exact hn
    have h' : (M : ℤ) = n * 2 ^ s := by exact_mod_cast h
    have : ((2 : ℤ) ^ s) ∣ (M : ℤ) := ⟨n, by rw [h']; ring⟩
    have : (2 ^ s) ∣ M := by exact_mod_cast this
    exact Nat.mod_eq_zero_of_dvd this
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    exact ⟨k, by rw [hk]; push_cast; field_simp⟩

theorem isOddInt_div_pow (M s : ℕ) :
    IsOddInt ((M : ℝ) / 2 ^ s) ↔ M % 2 ^ s = 0 ∧ M / 2 ^ s % 2 = 1 := by
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  constructor
  · rintro ⟨n, hn⟩
    have h : (M : ℝ) = (2 * n + 1) * 2 ^ s := by rw [div_eq_iff h2.ne'] at hn; exact hn
    have h' : (M : ℤ) = (2 * n + 1) * 2 ^ s := by exact_mod_cast h
    have hd : (M : ℤ) / 2 ^ s = 2 * n + 1 := by
      rw [h']; exact Int.mul_ediv_cancel _ (by positivity)
    have hm : (M : ℤ) % 2 ^ s = 0 := by rw [h']; exact Int.mul_emod_left _ _
    constructor
    · have : ((M % 2 ^ s : ℕ) : ℤ) = 0 := by push_cast; exact hm
      exact_mod_cast this
    · have : ((M / 2 ^ s % 2 : ℕ) : ℤ) = 1 := by push_cast; rw [hd]; omega
      exact_mod_cast this
  · rintro ⟨h1, h2'⟩
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
    have hq : M / 2 ^ s = k := by rw [hk]; exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hq] at h2'
    refine ⟨(k / 2 : ℕ), ?_⟩
    have hk2 : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
      have : k = 2 * (k / 2) + 1 := by omega
      exact_mod_cast this
    rw [hk]; push_cast; rw [mul_div_cancel_left₀ _ h2.ne']; exact hk2

/-- `M·2^e` with `M` odd... an integer `M ≥ 1` times `2^e`, `e ≥ 1`, is even. -/
theorem not_isOddInt_mul_pow (M : ℕ) (e : ℕ) (he : 1 ≤ e) : ¬ IsOddInt ((M : ℝ) * 2 ^ e) := by
  rintro ⟨n, hn⟩
  have h : ((M * 2 ^ e : ℕ) : ℤ) = 2 * n + 1 := by push_cast; exact_mod_cast hn
  have : (M * 2 ^ e) % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ]; simp [Nat.mul_mod]
  omega

/-! ## The word -/

set_option maxRecDepth 8000 in
/-- The value of a finite nonzero `y` from its magnitude word `a`: `|y| < 1` when `a < 127·2^23`,
else `|y| = (2^23 + a mod 2^23)·2^(a/2^23 - 150)`. -/
theorem abs_val_word {y : Binary32} (hf : F32.Fin32 y) :
    let a := ExecFloat.Binary.toNatBits y % 2 ^ 31
    (a < 127 * 2 ^ 23 → |F32.val y| < 1) ∧
      (127 * 2 ^ 23 ≤ a → |F32.val y| = ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℝ) * 2 ^ ((a / 2 ^ 23 : ℕ) - 150 : ℤ)) := by
  intro a
  have hlt : ExecFloat.Binary.toNatBits y < 2 ^ 32 := F32.bits32_lt y
  constructor
  · intro ha
    by_cases he : ExecFloat.Binary.toNatBits y / 2 ^ 23 % 256 = 0
    · -- subnormal: below 2^-126
      have := F32.abs_val_lt_of_word32 (x := y) (by omega)
      exact this.trans (by norm_num)
    · rw [F32.val_of_word y hf he, abs_mul, abs_mul]
      have hs : |(if ExecFloat.Binary.toNatBits y / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
        split_ifs <;> simp
      rw [hs, one_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hE : ((ExecFloat.Binary.toNatBits y / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 ≤ -24 := by omega
      have hM : ((2 ^ 23 + ExecFloat.Binary.toNatBits y % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
        have : 2 ^ 23 + ExecFloat.Binary.toNatBits y % 2 ^ 23 < 2 ^ 24 := by omega
        exact_mod_cast this
      have h3 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤
          2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hE
      have h4 : ((2 ^ 23 + ExecFloat.Binary.toNatBits y % 2 ^ 23 : ℕ) : ℝ) *
            2 ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤
          ((2 ^ 23 + ExecFloat.Binary.toNatBits y % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-24 : ℤ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : ((2 ^ 23 + ExecFloat.Binary.toNatBits y % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-24 : ℤ) <
          2 ^ 24 * 2 ^ (-24 : ℤ) := mul_lt_mul_of_pos_right hM (by positivity)
      have h6 : (2 : ℝ) ^ 24 * 2 ^ (-24 : ℤ) = 1 := by norm_num
      exact lt_of_le_of_lt h4 (h5.trans_eq h6)
  · intro ha
    have he : ExecFloat.Binary.toNatBits y / 2 ^ 23 % 256 ≠ 0 := by omega
    rw [F32.val_of_word y hf he, abs_mul, abs_mul]
    have hs : |(if ExecFloat.Binary.toNatBits y / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    rw [hs, one_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have h1 : ExecFloat.Binary.toNatBits y % 2 ^ 23 = a % 2 ^ 23 := by omega
    have h2 : ExecFloat.Binary.toNatBits y / 2 ^ 23 % 256 = a / 2 ^ 23 := by
      have : a < 255 * 2 ^ 23 + 2 ^ 23 := by omega
      omega
    rw [h1, h2]

end Mathri.Pow

namespace Mathri.Pow

open FloatLib.Floats

private theorem be_nat (ay : BitVec 32) : (ay >>> 23).toNat = ay.toNat / 2 ^ 23 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem yShift_nat (ay : BitVec 32) (h1 : ay.toNat / 2 ^ 23 ≤ 150) (h2 : 119 ≤ ay.toNat / 2 ^ 23) :
    (yShift ay).toNat % 32 = 150 - ay.toNat / 2 ^ 23 := by
  have hlt := ay.isLt
  unfold yShift
  rw [BitVec.toNat_and, BitVec.toNat_sub, be_nat]
  rw [show (31#32).toNat = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (150#32).toNat = 150 by rfl]
  have : ay.toNat / 2 ^ 23 < 2 ^ 32 := by omega
  rw [show 2 ^ 32 - ay.toNat / 2 ^ 23 + 150 = (150 - ay.toNat / 2 ^ 23) + 2 ^ 32 by omega,
    Nat.add_mod_right]
  omega

/-- The low `s` bits, `s = 150 - be` with `be` the biased exponent. -/
private theorem yFracZero_iff (ay : BitVec 32) (h1 : ay.toNat / 2 ^ 23 ≤ 150) (h2 : 126 < ay.toNat / 2 ^ 23) :
    yFracZero ay = true ↔ ay.toNat % 2 ^ (150 - ay.toNat / 2 ^ 23) = 0 := by
  have hs := yShift_nat ay h1 (by omega)
  unfold yFracZero
  rw [hs, decide_eq_true_iff]
  set k := 150 - ay.toNat / 2 ^ 23 with hk
  have hk23 : k ≤ 23 := by omega
  have hp : (1#32 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, show (1#32).toNat = 1 by rfl, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hm : ((1#32 <<< k) - 1#32).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, hp, show (1#32).toNat = 1 by rfl]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  rw [← BitVec.toNat_inj, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The tests of the word, in numbers: `be = a / 2^23`, `s = 150 - be`. -/
private theorem yIntW_nat (ay : BitVec 32) :
    yIntW ay = true ↔ (149 < ay.toNat / 2 ^ 23 ∨
      (126 < ay.toNat / 2 ^ 23 ∧ ay.toNat % 2 ^ (150 - ay.toNat / 2 ^ 23) = 0)) := by
  unfold yIntW
  rw [be_nat, show (149#32).toNat = 149 by rfl, show (126#32).toNat = 126 by rfl]
  by_cases h1 : 149 < ay.toNat / 2 ^ 23
  · simp only [h1, decide_true, ite_true, true_or]
  · by_cases h2 : 126 < ay.toNat / 2 ^ 23
    · simp only [h1, h2, decide_false, decide_true, ite_true, Bool.false_eq_true, ite_false,
        false_or, true_and]
      exact yFracZero_iff ay (by omega) h2
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false, false_or, false_and]

private theorem yOddW_nat (ay : BitVec 32) :
    yOddW ay = true ↔ (ay.toNat / 2 ^ 23 < 151 ∧ 126 < ay.toNat / 2 ^ 23 ∧
      ay.toNat % 2 ^ (150 - ay.toNat / 2 ^ 23) = 0 ∧
      ay.toNat / 2 ^ (150 - ay.toNat / 2 ^ 23) % 2 = 1) := by
  unfold yOddW
  rw [be_nat, show (151#32).toNat = 151 by rfl, show (126#32).toNat = 126 by rfl]
  by_cases h1 : ay.toNat / 2 ^ 23 < 151
  · by_cases h2 : 126 < ay.toNat / 2 ^ 23
    · simp only [h1, h2, decide_true, ite_true, true_and]
      have hfz := yFracZero_iff ay (by omega) h2
      have hs := yShift_nat ay (by omega) (by omega)
      by_cases h4 : yFracZero ay = true
      · simp only [h4, ite_true, decide_eq_true_iff]
        have hsh : ((ay >>> ((yShift ay).toNat % 32)) &&& 1#32).toNat =
            ay.toNat / 2 ^ (150 - ay.toNat / 2 ^ 23) % 2 := by
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hs, Nat.shiftRight_eq_div_pow,
            show (1#32).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        rw [← BitVec.toNat_inj, hsh, show (1#32).toNat = 1 by rfl]
        exact ⟨fun h => ⟨hfz.1 h4, h⟩, fun h => h.2⟩
      · simp only [h4, Bool.false_eq_true, ite_false, false_iff]
        intro h; exact h4 (hfz.2 h.1)
    · simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false,
        false_and, and_false]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, false_and]


theorem isInt_abs {r : ℝ} : IsInt |r| ↔ IsInt r := by
  rcases abs_choice r with h | h <;> rw [h]; exact isInt_neg

theorem isOddInt_abs {r : ℝ} : IsOddInt |r| ↔ IsOddInt r := by
  rcases abs_choice r with h | h <;> rw [h]; exact isOddInt_neg

/-- `(2^23 + a mod 2^23) mod 2^s = a mod 2^s` and the quotients' parities, for `s ≤ 23`. -/
private theorem mant_mod (a s : ℕ) (hs : s ≤ 23) : (2 ^ 23 + a % 2 ^ 23) % 2 ^ s = a % 2 ^ s := by
  have hd : 2 ^ s ∣ 2 ^ 23 := Nat.pow_dvd_pow 2 hs
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, Nat.mod_mod_of_dvd _ hd]

private theorem mant_div_parity (a s : ℕ) (hs : s ≤ 23) (ha : a / 2 ^ 23 % 2 = 1) :
    (2 ^ 23 + a % 2 ^ 23) / 2 ^ s % 2 = a / 2 ^ s % 2 := by
  interval_cases s <;> omega

theorem isInt_val_iff {y : Binary32} (hf : F32.Fin32 y) (h0 : F32.val y ≠ 0) (ay : BitVec 32)
    (ha : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31) :
    yIntW ay = true ↔ IsInt (F32.val y) := by
  rw [yIntW_nat, ← isInt_abs]
  obtain ⟨hlo, hhi⟩ := abs_val_word hf
  rw [← ha] at hlo hhi
  have hn : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≠ 0 := by
    obtain ⟨-, -, -, hz⟩ := F32.val_word_sign y hf
    exact fun h => h0 (hz h)
  by_cases h127 : ay.toNat < 127 * 2 ^ 23
  · have h1 := hlo h127
    have hpos : 0 < |F32.val y| := abs_pos.2 h0
    constructor
    · intro h; omega
    · rintro ⟨n, hn'⟩
      rw [hn'] at h1 hpos
      have : n < 1 := by exact_mod_cast h1
      have : 0 < n := by exact_mod_cast hpos
      omega
  · have hv := hhi (not_lt.1 h127)
    rw [hv]
    have hbe : 127 ≤ ay.toNat / 2 ^ 23 := by omega
    by_cases h150 : 150 ≤ ay.toNat / 2 ^ 23
    · have : ((ay.toNat / 2 ^ 23 : ℕ) - 150 : ℤ) = ((ay.toNat / 2 ^ 23 - 150 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
      exact ⟨fun _ => isInt_mul_pow _ _, fun _ => by omega⟩
    · set k := 150 - ay.toNat / 2 ^ 23 with hk
      have : ((ay.toNat / 2 ^ 23 : ℕ) - 150 : ℤ) = -(k : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast, ← div_eq_mul_inv, isInt_div_pow, mant_mod _ _ (by omega)]
      constructor
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact h
      · intro h; exact .inr ⟨by omega, h⟩

theorem isOddInt_val_iff {y : Binary32} (hf : F32.Fin32 y) (h0 : F32.val y ≠ 0) (ay : BitVec 32)
    (ha : ay.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31) :
    yOddW ay = true ↔ IsOddInt (F32.val y) := by
  rw [yOddW_nat, ← isOddInt_abs]
  obtain ⟨hlo, hhi⟩ := abs_val_word hf
  rw [← ha] at hlo hhi
  by_cases h127 : ay.toNat < 127 * 2 ^ 23
  · have h1 := hlo h127
    have hpos : 0 < |F32.val y| := abs_pos.2 h0
    constructor
    · intro h; omega
    · rintro ⟨n, hn'⟩
      rw [hn'] at h1 hpos
      have : 2 * n + 1 < 1 := by exact_mod_cast h1
      have : 0 < 2 * n + 1 := by exact_mod_cast hpos
      omega
  · have hv := hhi (not_lt.1 h127)
    rw [hv]
    have hbe : 127 ≤ ay.toNat / 2 ^ 23 := by omega
    by_cases h151 : 151 ≤ ay.toNat / 2 ^ 23
    · have : ((ay.toNat / 2 ^ 23 : ℕ) - 150 : ℤ) = ((ay.toNat / 2 ^ 23 - 150 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
      exact ⟨fun h => by omega, fun h => absurd h (not_isOddInt_mul_pow _ _ (by omega))⟩
    · set k := 150 - ay.toNat / 2 ^ 23 with hk
      have : ((ay.toNat / 2 ^ 23 : ℕ) - 150 : ℤ) = -(k : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast, ← div_eq_mul_inv, isOddInt_div_pow,
        mant_mod _ _ (by omega)]
      have hlt := ay.isLt
      have hpar : (2 ^ 23 + ay.toNat % 2 ^ 23) / 2 ^ k % 2 = ay.toNat / 2 ^ k % 2 := by
        by_cases hk23 : k = 23
        · -- `be = 127`, odd
          have h127' : ay.toNat / 2 ^ 23 = 127 := by omega
          rw [hk23]
          have : (2 ^ 23 + ay.toNat % 2 ^ 23) / 2 ^ 23 = 1 := by omega
          omega
        · have : k ≤ 22 := by omega
          interval_cases k <;> omega
      rw [hpar]
      constructor
      · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h1, h2⟩

end Mathri.Pow
