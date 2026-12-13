/-
What both formats' `pown` shells read off the exponent `n`, a 64-bit two's complement word: its sign
(`nneg_iff`), its parity (`odd_dec`), and the sign of `x^n` (`zpow_sign`).
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Pow

/-! ## The exponent's word -/

theorem nneg_iff (n : BitVec 64) : 0x7fffffffffffffff < n.toNat ↔ n.toInt < 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := n.isLt
  split_ifs with h <;> omega

theorem odd_dec (n : BitVec 64) :
    decide ((n &&& 1#64) = 1#64) = decide (n.toInt % 2 = 1) := by
  apply decide_eq_decide.2
  have h1 : (n &&& 1#64).toNat = n.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : n.toInt % 2 = (n.toNat % 2 : ℕ) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs <;> omega
  rw [← BitVec.toNat_inj, h1, h2, show (1#64).toNat = 1 from rfl]
  omega

theorem n_ne_dec (n : BitVec 64) (h : n ≠ 0) : decide (n = 0#64) = false := by simpa using h

/-! ## The sign of `x^n` -/

open Classical in
/-- The sign of `x^n`: `-|x|^n` for `x < 0` and an odd `n`. -/
theorem zpow_sign {x : ℝ} (hx : x ≠ 0) (n : ℤ) :
    x ^ n = (if x < 0 ∧ n % 2 = 1 then -1 else 1) * |x| ^ n := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ x = -a := ⟨-x, by linarith, by ring⟩
    rw [abs_neg, abs_of_pos ha]
    rcases Int.even_or_odd n with he | ho
    · rw [ite_eq_right (fun h => by obtain ⟨j, hj⟩ := he; omega), one_mul, he.neg_zpow]
    · rw [ite_eq_left ⟨hn, by obtain ⟨j, hj⟩ := ho; omega⟩, ho.neg_zpow]
      ring
  · rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hp.le)), one_mul, abs_of_pos hp]

end Mathri.Pow
