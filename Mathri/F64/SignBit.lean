/-
Sign-bit operations on binary64 words (`BitVec 64`): the sign `0x8000000000000000`, the magnitude
mask `0x7fffffffffffffff`, and the steps of `Mathri.F64.endsSF`, negated for a word with the sign
bit. Proved through `toNat` and `omega`, so that no proof rests on `bv_decide`'s native evaluation
(an axiom beyond Lean's three).
-/
module

@[expose] public section

namespace Mathri.F64

private theorem nat_xor_top {m : Nat} (h : m < 2 ^ 63) : m ^^^ 2 ^ 63 = m + 2 ^ 63 := by
  rw [← Nat.or_two_pow_eq_add_of_lt h]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : 63 = i
  · subst hi; simp [Nat.testBit_lt_two_pow h]
  · simp [hi]

/-- Flipping the sign bit adds `2^63`. -/
theorem toNat_xor_sign64 (x : BitVec 64) :
    (x ^^^ 0x8000000000000000#64).toNat = (x.toNat + 2 ^ 63) % 2 ^ 64 := by
  rw [BitVec.toNat_xor, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  have hx := x.isLt
  by_cases h : x.toNat < 2 ^ 63
  · rw [nat_xor_top h]; omega
  · obtain ⟨m, hm⟩ : ∃ m, x.toNat = m + 2 ^ 63 := ⟨x.toNat - 2 ^ 63, by omega⟩
    have e : (m + 2 ^ 63) ^^^ 2 ^ 63 = m := by
      rw [← nat_xor_top (by omega : m < 2 ^ 63), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hm, e]; omega

/-- The magnitude of a word: the word without its sign bit. -/
theorem toNat_and_mag64 (x : BitVec 64) :
    (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A magnitude with the sign bit set. -/
theorem toNat_mag_or_sign64 (u : BitVec 64) :
    ((u &&& 0x7fffffffffffffff#64) ||| 0x8000000000000000#64).toNat = u.toNat % 2 ^ 63 + 2 ^ 63 := by
  rw [BitVec.toNat_or, toNat_and_mag64, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
    Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide))]

private theorem nat_and_top {m : Nat} (h : m < 2 ^ 63) : m &&& 2 ^ 63 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hi : 63 = i
  · subst hi; simp [Nat.testBit_lt_two_pow h]
  · simp [hi]

private theorem nat_add_and_top {m : Nat} (h : m < 2 ^ 63) : (m + 2 ^ 63) &&& 2 ^ 63 = 2 ^ 63 := by
  rw [← nat_xor_top h]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : 63 = i
  · subst hi; simp [Nat.testBit_lt_two_pow h]
  · simp [hi]

/-- The sign bit of a word below `2^63` is clear. -/
theorem and_sign_lt (z : BitVec 64) (h : z < 0x8000000000000000#64) :
    z &&& 0x8000000000000000#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.lt_def, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] at h
  rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, nat_and_top h]
  rfl

/-- The sign bit of a word from `2^63` up is set. -/
theorem and_sign_ge (z : BitVec 64) (h : ¬ z < 0x8000000000000000#64) :
    z &&& 0x8000000000000000#64 = 0x8000000000000000#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.lt_def, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] at h
  have := z.isLt
  obtain ⟨m, hm⟩ : ∃ m, z.toNat = m + 2 ^ 63 := ⟨z.toNat - 2 ^ 63, by omega⟩
  rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, hm,
    nat_add_and_top (by omega)]

/-- Flipping the sign bit keeps the magnitude. -/
theorem xor_sign_and_mag64 (e : BitVec 64) :
    (e ^^^ 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 = e &&& 0x7fffffffffffffff#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_mag64, toNat_and_mag64, toNat_xor_sign64]
  omega

/-- Flipping the sign bit flips the test of the sign. -/
theorem xor_sign_lt_iff64 (e : BitVec 64) :
    e ^^^ 0x8000000000000000#64 < 0x8000000000000000#64 ↔ ¬ e < 0x8000000000000000#64 := by
  rw [BitVec.lt_def, BitVec.lt_def, toNat_xor_sign64,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  have := e.isLt
  omega

/-- Setting the sign bit of a magnitude keeps the magnitude. -/
theorem mag_or_sign_mag64 (u : BitVec 64) :
    ((u &&& 0x7fffffffffffffff#64) ||| 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 =
      u &&& 0x7fffffffffffffff#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_mag64, toNat_mag_or_sign64, toNat_and_mag64]
  omega

/-- A magnitude with the sign bit set is not below `2^63`. -/
theorem mag_or_sign_ge64 (u : BitVec 64) :
    ¬ ((u &&& 0x7fffffffffffffff#64) ||| 0x8000000000000000#64) < 0x8000000000000000#64 := by
  rw [BitVec.lt_def, toNat_mag_or_sign64, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  omega

/-- The steps of `endsSF`: kept for a word below `2^63`, negated from `2^63` up. -/
theorem steps_sign64 (wc d : BitVec 64) :
    (d ^^^ (0#64 - (wc >>> 63))) - (0#64 - (wc >>> 63)) =
      if wc < 0x8000000000000000#64 then d else 0 - d := by
  split
  · have : wc >>> 63 = 0 := by bv_omega
    rw [this]; simp
  · have : 0#64 - wc >>> 63 = BitVec.allOnes 64 := by
      have : wc >>> 63 = 1 := by bv_omega
      rw [this]; decide
    rw [this, BitVec.xor_allOnes]
    bv_omega

end Mathri.F64
