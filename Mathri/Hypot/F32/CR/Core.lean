/-
The `hypotf` kernel rounds to binary32 as `h = √(x² + y²)` does (`hk_round`), on finite `x`, `y`
not both zero: the slow path (`slow_round`), and the three cases of `hkF`.
-/
module

public import Mathri.Hypot.F32.CR.Kernel
public import Mathri.Hypot.F32.CR.Slow
public import Mathri.Hypot.F32.CR.Tiny

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem toNat_ofNat_bits (a : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat = ExecFloat.Binary.toNatBits a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)]

/-- The midpoint word and its neighbours. -/
theorem mb_toNat (t : BitVec 64) (ht : t.toNat < 2 ^ 63) :
    ((t >>> 29 <<< 29) + 0x10000000#64).toNat = t.toNat / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 ∧
    ((t >>> 29 <<< 29) + 0x10000000#64 + 1#64).toNat = t.toNat / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 + 1 ∧
    ((t >>> 29 <<< 29) + 0x10000000#64 - 1#64).toNat = t.toNat / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1 := by
  generalize hn : t.toNat = n at ht
  have h1 : (t >>> 29 <<< 29).toNat = n / 2 ^ 29 * 2 ^ 29 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hn, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have c1 : (0x10000000#64).toNat = 2 ^ 28 := rfl
  have c2 : (1#64).toNat = 1 := rfl
  have h2 : ((t >>> 29 <<< 29) + 0x10000000#64).toNat = n / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 := by
    rw [BitVec.toNat_add, h1, c1]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h2, ?_, ?_⟩
  · rw [BitVec.toNat_add, h2, c2]; exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_sub, h2, c2]
    have : 2 ^ 64 - 1 + (n / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) =
        (n / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

/-- The test of the kernel: the low 29 bits within 2 of `2^28`. -/
theorem near_iff (t : BitVec 64) :
    ((t + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat ↔
      2 ^ 28 - 2 ≤ t.toNat % 2 ^ 29 ∧ t.toNat % 2 ^ 29 ≤ 2 ^ 28 + 2 := by
  have c : (0x1fffffff#64).toNat = 2 ^ 29 - 1 := rfl
  rw [BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  simp only [wNear, BitVec.toNat_ofNat]
  omega

/-- From `|r - h| ≤ c·h` to `|h - r| ≤ 7/4·2^-53·r`. -/
theorem rel_flip {r h : ℝ} (h0 : 0 ≤ h)
    (e : |r - h| ≤ (3 / 2 + 1 / 2 ^ 28) * 2 ^ (-53 : ℤ) * h) :
    |h - r| ≤ 7 / 4 * 2 ^ (-53 : ℤ) * r := by
  rw [zpow_neg] at e ⊢
  rw [abs_sub_comm]
  have e' := abs_le.1 e
  have hr : (1 - 1 / 2 ^ 51) * h ≤ r := by nlinarith only [e'.1, h0]
  rw [abs_le]; constructor <;> nlinarith only [e'.1, e'.2, hr, h0]

/-- A square is zero or normal. -/
theorem sq_zero_or {x : Binary32} (hx : F32.Fin32 x) :
    val (sqF x) = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val (sqF x) := by
  rw [(sqF_spec hx).2]
  by_cases h0 : F32.val x = 0
  · left; rw [h0]; norm_num
  · right
    have := pow_le_pow_left₀ (two_zpow_pos _).le (abs_ge_of_ne hx h0) 2
    rw [sq_abs, ← zpow_natCast, ← zpow_mul] at this
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) this

/-- A multiple of `2^-300` is zero or at least `2^-300`. -/
theorem int_gap {v : ℝ} {M : ℤ} (hv : v = M * 2 ^ (-300 : ℤ)) :
    v = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |v| := by
  by_cases hM : M = 0
  · left; rw [hv, hM]; simp
  · right
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos _)]
    have : (1 : ℝ) ≤ |(M : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hM
    nlinarith only [this, two_zpow_pos (-300 : ℤ)]

set_option maxRecDepth 8000 in
/-- The squares and their sum are at most `2^1000`. -/
theorem sq_small {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    val (sqF x) ≤ 2 ^ (1000 : ℤ) ∧ val (sqF y) ≤ 2 ^ (1000 : ℤ) ∧ val (sF x y) ≤ 2 ^ (1000 : ℤ) := by
  have e : 2 * ((2 : ℝ) ^ (128 : ℤ)) ^ 2 ≤ 2 ^ (1000 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g : OnGrid ((2 : ℝ) ^ (1000 : ℤ)) := by
    simpa using onGrid_of_int 1 1000 (by norm_num) (by norm_num)
  have h1 := sq_le hx
  have h2 := sq_le hy
  rw [(sqF_spec hx).2, (sqF_spec hy).2, (sF_spec hx hy).2]
  have hN : F32.val x ^ 2 + F32.val y ^ 2 ≤ 2 ^ (1000 : ℤ) := by
    generalize ((2 : ℝ) ^ (128 : ℤ)) ^ 2 = B at h1 h2 e
    linarith only [h1, h2, e]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hN, sq_nonneg (F32.val y)]
  · linarith only [hN, sq_nonneg (F32.val x)]
  · rw [← roundAt_of_onGrid g]; exact Model.roundAt_mono fmt hN

end Mathri.Hypot.F32
