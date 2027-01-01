/-
The power of two below a positive double (`pw2_spec`), and exact products with powers of two (`mul_p2`, `div_p2`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrC
public import Mathri.Special.BetaincReg.F64.Dif
import Mathri.F64.Normal
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64

private theorem mask (n : ℕ) (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n &&& 0x7ff0000000000000#64).toNat = n / 2 ^ 52 * 2 ^ 52 := by
  have e : BitVec.ofNat 64 n &&& 0x7ff0000000000000#64 = ((BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64) >>> 52) <<< 52 := by
    generalize BitVec.ofNat 64 n = v
    -- bit by bit, so that no proof rests on `bv_decide`'s native evaluation
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    interval_cases i <;> simp
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The power of two** at or below a positive normal number. -/
theorem pw2_spec (f : Bool) {x : Binary64} (fx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    ∃ e : ℤ, Fin64 (pw2T f x) ∧ val (pw2T f x) = 2 ^ e ∧ (2 : ℝ) ^ e ≤ val x ∧ val x < 2 ^ (e + 1) ∧ -1022 ≤ e ∧ e ≤ 1023 := by
  obtain ⟨h1, h2, -⟩ := pos_word fx h
  have h3 := sp64_fin_lt fx
  rw [Nat.mod_eq_of_lt h1] at h3
  have v := val_ws fx h2 h3
  unfold pw2T
  generalize ExecFloat.Binary.toNatBits x = n at *
  rw [mask n (by omega)]
  obtain ⟨g1, g2⟩ := val_ofNatBits_normal false (n / 2 ^ 52) 0 (by omega) (by omega) (by norm_num)
  simp only [Bool.false_eq_true, ite_false, zero_add, add_zero, one_mul] at g1 g2
  have p : (0 : ℝ) < 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := by positivity
  have e52 : (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) = 2 ^ 52 * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    rw [show ((n / 2 ^ 52 : ℕ) : ℤ) - 1023 = 52 + (((n / 2 ^ 52 : ℕ) : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]; norm_num
  have r : (n % 2 ^ 52 : ℕ) < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have r' : ((n % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast r
  have r0 : (0 : ℝ) ≤ ((n % 2 ^ 52 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((n / 2 ^ 52 : ℕ) : ℤ) - 1023, g1, ?_, ?_, ?_, by omega, by omega⟩
  · rw [g2, e52]; push_cast; ring
  · rw [v, e52, Nat.cast_add]; push_cast
    exact mul_le_mul_of_nonneg_right (by push_cast at r0; linarith only [r0]) p.le
  · rw [v, zpow_add_one₀ (by norm_num), e52, Nat.cast_add]
    have := mul_lt_mul_of_pos_right r' p
    push_cast at this ⊢
    linarith only [this]

/-- A product with a power of two that stays on the grid. -/
theorem mul_p2 {x s : Binary64} {e : ℤ} (fx : Fin64 x) (fs : Fin64 s) (vs : val s = 2 ^ e) (g : OnGrid (val x * 2 ^ e)) (h : |val x * 2 ^ e| ≤ 2 ^ 1000) :
    Fin64 (x * s) ∧ val (x * s) = val x * 2 ^ e := by
  obtain ⟨f, -, -⟩ := op_mul fx fs (by rwa [vs])
  exact ⟨f, by rw [mul_exact f (by rwa [vs]), vs]⟩

/-- A power of two is a double. -/
theorem grid_p2 {e : ℤ} (h : -1074 ≤ e) : OnGrid ((2 : ℝ) ^ e) := by
  have := onGrid_of_int 1 e (by norm_num) h
  rwa [Int.cast_one, one_mul] at this

/-- The quotient of two powers of two. -/
theorem div_p2 {r s : Binary64} {d e : ℤ} (fr : Fin64 r) (fs : Fin64 s) (vr : val r = 2 ^ d) (vs : val s = 2 ^ e) (h0 : -1074 ≤ d - e) (h1 : d - e ≤ 1000) :
    Fin64 (r / s) ∧ val (r / s) = 2 ^ (d - e) := by
  have q : val r / val s = 2 ^ (d - e) := by rw [vr, vs, zpow_sub₀ (by norm_num)]
  have f := div_fin fr fs (by rw [vs]; positivity) (by
    rw [q, abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact ⟨f, by rw [div_val fs f, q, roundAt_of_onGrid (grid_p2 h0)]⟩

/-- A double times a power of two is a double when it is not subnormal (nor too large). -/
theorem grid_shift {x : ℝ} (g : OnGrid x) {k : ℤ} (h : (2 : ℝ) ^ (-1020 : ℤ) ≤ |x * 2 ^ k|) : OnGrid (x * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, -⟩ := g
  have m1 : |(m : ℝ)| ≤ 2 ^ (53 : ℤ) := by exact_mod_cast hm.le
  rw [mul_assoc, ← zpow_add₀ (by norm_num)] at h ⊢
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + k))] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_right m1 (by positivity))
  rw [← zpow_add₀ (by norm_num)] at h1
  have h2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  exact onGrid_of_int m _ hm (by omega)

/-- The least positive double. -/
theorem ge_least {x : Binary64} (fx : Fin64 x) (h : 0 < val x) : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x := by
  obtain ⟨m, e, hv, -, he⟩ := onGrid_val fx
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  rw [hv] at h ⊢
  have m0 : (0 : ℤ) < m := by exact_mod_cast pos_of_mul_pos_left h e0.le
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left e0.le m1)

end Mathri.Special.BetaincInv.F64
