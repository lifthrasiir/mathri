/-
Word identities of the CellPoly programs, proved bit by bit or through `toNat`, so that no proof
rests on `bv_decide`'s native evaluation.
-/
module

public import Mathlib.Data.BitVec

@[expose] public section

namespace Mathri.CellPoly

/-- `and` distributes over `xor`. -/
theorem bv_xor_and (a b c : BitVec 32) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor, Bool.and_xor_distrib_right]

/-- Bit 0 is `0` or `1`. -/
theorem bv_and_one (a : BitVec 32) : a &&& 1#32 = 0#32 ∨ a &&& 1#32 = 1#32 := by
  have h := BitVec.toNat_and a 1#32
  have : (a &&& 1#32).toNat < 2 := by rw [h]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  rcases (show (a &&& 1#32).toNat = 0 ∨ (a &&& 1#32).toNat = 1 by omega) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

/-- Flipping bit 0 flips its test. -/
theorem bv_xor_one (a : BitVec 32) : (a ^^^ 1#32) &&& 1#32 = 1#32 ↔ ¬ a &&& 1#32 = 1#32 := by
  rw [bv_xor_and, show (1#32 : BitVec 32) &&& 1#32 = 1#32 by decide]
  rcases bv_and_one a with h | h <;> rw [h] <;> decide

/-- A constant whose `and` with `c` vanishes leaves `a &&& c` alone under `xor`. -/
theorem bv_xor_and_of (a b c : BitVec 32) (h : b &&& c = 0#32) : (a ^^^ b) &&& c = a &&& c := by
  rw [bv_xor_and, h, BitVec.xor_zero]

end Mathri.CellPoly
