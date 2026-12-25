/-
The choice of `k` in the half-angle kernel of the binary32 `atanh` (`Mathri.Asinh.F32.HalfAtanhKer`), on the
words of `n = 1 + a` and `D = 1 - a` (`atKK_spec`): `n/D = 2^k·z` with `z` in `[0.8, 1.75]`.
-/
module

public import Mathri.Asinh.F32.Half
public import Mathri.F32.Word
import Mathri.Asinh.HalfSel

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word `C`: `127 + 1/4` in the exponent field. -/
def wAtSel : BitVec 32 := 0x3fa00000#32

/-- `kk = k + 127`. -/
def atKK (n D : Binary32) : BitVec 32 := (wordOf n - wordOf D + wAtSel) >>> 23

/-- The word of the choice, on naturals. -/
private theorem atKK_word {n D : Binary32} {e m d g : ℕ} (w1 : ExecFloat.Binary.toNatBits n = e * 2 ^ 23 + m)
    (w2 : ExecFloat.Binary.toNatBits D = d * 2 ^ 23 + g) (hm : m < 2 ^ 23) (hg : g < 2 ^ 23) (he1 : 127 ≤ e)
    (he2 : e < 128 ∨ (e = 128 ∧ m = 0)) (hd1 : 105 ≤ d ∨ (d = 104 ∧ 2 ^ 22 ≤ g)) (hd2 : d < 127 ∨ (d = 127 ∧ g = 0)) :
    ∃ k : ℕ, (atKK n D).toNat = k + 127 ∧ k ≤ 23 ∧
      (k + 127) * 2 ^ 23 + d * 2 ^ 23 + g ≤ (e + 127) * 2 ^ 23 + m + 2097152 ∧
      (e + 127) * 2 ^ 23 + m + 2097152 < (k + 127 + 1) * 2 ^ 23 + d * 2 ^ 23 + g := by
  have hT : (wordOf n - wordOf D + wAtSel).toNat =
      (e + 127) * 2 ^ 23 + m + 2097152 - (d * 2 ^ 23 + g) := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, wordOf_toNat, wordOf_toNat, w1, w2,
      show wAtSel.toNat = 127 * 2 ^ 23 + 2097152 from by
        decide]
    omega
  have hkk : (atKK n D).toNat =
      ((e + 127) * 2 ^ 23 + m + 2097152 - (d * 2 ^ 23 + g)) / 2 ^ 23 := by
    unfold atKK; rw [BitVec.toNat_ushiftRight, hT, Nat.shiftRight_eq_div_pow]
  refine ⟨((e + 127) * 2 ^ 23 + m + 2097152 - (d * 2 ^ 23 + g)) / 2 ^ 23 - 127, ?_, ?_, ?_, ?_⟩
  · rw [hkk]; omega
  all_goals omega

/-- The choice of `k` on `n` and `D`. -/
theorem atKK_spec {n D : Binary32} (fn : Fin32 n) (fD : Fin32 D) (n0 : 1 ≤ val n) (n1 : val n ≤ 2)
    (D0 : 3 / 2 ^ 24 ≤ val D) (D1 : val D ≤ 1) :
    ∃ k : ℕ, (atKK n D).toNat = k + 127 ∧ k ≤ 23 ∧
      8 / 10 ≤ val n / (2 ^ (k : ℤ) * val D) ∧ val n / (2 ^ (k : ℤ) * val D) ≤ 175 / 100 := by
  have m100 : (2 : ℝ) ^ (-100 : ℤ) ≤ 3 / 2 ^ 24 := by
    refine le_trans ?_ (by norm_num : (2 : ℝ) ^ (-23 : ℤ) ≤ 3 / 2 ^ 24)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨e, m, w1, hm, e1, e2, v1⟩ := word_split fn (m100.trans (le_trans (by norm_num) n0))
  obtain ⟨d, g, w2, hg, d1, d2, v2⟩ := word_split fD (m100.trans D0)
  have fr : ∀ {j : ℕ}, j < 2 ^ 23 → (0 : ℝ) ≤ (j : ℝ) / 2 ^ 23 ∧ (j : ℝ) / 2 ^ 23 < 1 := fun h =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; exact_mod_cast h⟩
  obtain ⟨f0, f1⟩ := fr hm
  obtain ⟨g0, g1⟩ := fr hg
  -- the exponents
  have lt_of : ∀ {i j : ℤ}, (2 : ℝ) ^ i < 2 ^ j → i < j := fun h =>
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have p1 := two_zpow_pos ((e : ℤ) - 127)
  have p2 := two_zpow_pos ((d : ℤ) - 127)
  have he1 : 127 ≤ e := by
    have : (0 : ℤ) < (e : ℤ) - 127 + 1 := lt_of (by
      rw [zpow_add₀ (by norm_num), zpow_zero, zpow_one]
      have := mul_lt_mul_of_pos_left (show 1 + (m : ℝ) / 2 ^ 23 < 2 by linarith only [f1]) p1
      linarith only [this, v1, n0])
    omega
  have he2 : e < 128 ∨ (e = 128 ∧ m = 0) := by
    have h1 : (e : ℤ) - 127 < 2 := lt_of (by
      have := mul_nonneg p1.le f0
      norm_num; linarith only [this, v1, n1])
    by_cases h : e < 128
    · exact .inl h
    · refine .inr ⟨by omega, ?_⟩
      rw [show (e : ℤ) - 127 = 1 by omega, zpow_one] at v1
      have h2 : (m : ℝ) / 2 ^ 23 ≤ 0 := by linarith only [v1, n1]
      rw [div_le_iff₀ (by positivity), zero_mul] at h2
      exact_mod_cast le_antisymm h2 (Nat.cast_nonneg m)
  have hd1 : 105 ≤ d ∨ (d = 104 ∧ 2 ^ 22 ≤ g) := by
    have h1 : (-23 : ℤ) < (d : ℤ) - 127 + 1 := lt_of (by
      rw [zpow_add₀ (by norm_num), zpow_one, show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]
      have := mul_lt_mul_of_pos_left (show 1 + (g : ℝ) / 2 ^ 23 < 2 by linarith only [g1]) p2
      have e3 : (1 : ℝ) / 2 ^ 23 ≤ 3 / 2 ^ 24 := by norm_num
      linarith only [this, v2, D0, e3])
    by_cases h : 105 ≤ d
    · exact .inl h
    · refine .inr ⟨by omega, ?_⟩
      rw [show (d : ℤ) - 127 = -23 by omega, show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num] at v2
      have h2 : (1 : ℝ) / 2 ≤ (g : ℝ) / 2 ^ 23 := by
        have e3 : (3 : ℝ) / 2 ^ 24 = 1 / 2 ^ 23 * (3 / 2) := by norm_num
        rw [e3, v2] at D0
        linarith only [le_of_mul_le_mul_left D0 (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (2 : ℝ) ^ 22 ≤ g := by linarith only [h2]
      exact_mod_cast h3
  have hd2 : d < 127 ∨ (d = 127 ∧ g = 0) := by
    have h1 : (d : ℤ) - 127 < 1 := lt_of (by
      have := mul_nonneg p2.le g0
      norm_num; linarith only [this, v2, D1])
    by_cases h : d < 127
    · exact .inl h
    · refine .inr ⟨by omega, ?_⟩
      rw [show (d : ℤ) - 127 = 0 by omega, zpow_zero, one_mul] at v2
      have h2 : (g : ℝ) / 2 ^ 23 ≤ 0 := by linarith only [v2, D1]
      rw [div_le_iff₀ (by positivity), zero_mul] at h2
      exact_mod_cast le_antisymm h2 (Nat.cast_nonneg g)
  obtain ⟨k, hk, hk23, a1, a2⟩ := atKK_word w1 w2 hm hg he1 he2 hd1 hd2
  refine ⟨k, hk, hk23, ?_⟩
  rw [v1, v2]
  have b1 : (((k + 127) * 2 ^ 23 + d * 2 ^ 23 + g : ℕ) : ℝ) ≤
      (((e + 127) * 2 ^ 23 + m + 2097152 : ℕ) : ℝ) := by exact_mod_cast a1
  have b2 : (((e + 127) * 2 ^ 23 + m + 2097152 : ℕ) : ℝ) <
      (((k + 127 + 1) * 2 ^ 23 + d * 2 ^ 23 + g : ℕ) : ℝ) := by exact_mod_cast a2
  push_cast at b1 b2
  refine sel_quot f0 f1 g0 g1 ?_ ?_ <;>
    push_cast <;> linarith only [b1, b2]

end Mathri.Asinh.F32
