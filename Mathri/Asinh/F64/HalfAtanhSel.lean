/-
The choice of `k` in the half-angle kernel of the binary64 `atanh` (`Mathri.Asinh.F64.HalfAtanhKer`), on the
words of `n = 1 + a` and `D = 1 - a` (`atKK_spec`): `n/D = 2^k·z` with `z` in `[0.8, 1.75]`.
-/
module

public import Mathri.Asinh.F64.Half
import Mathri.Asinh.HalfSel
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.Log.F64.CR.FastDD
import Mathri.Log2.Red
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word `C`: `1023 + 1/4` in the exponent field. -/
def wAtSel : BitVec 64 := 0x3ff4000000000000#64

/-- `kk = k + 1023`. -/
def atKK (n D : Binary64) : BitVec 64 := (F64.bits64 n - F64.bits64 D + wAtSel) >>> 52

/-- The word of the choice, on naturals. -/
private theorem atKK_word {n D : Binary64} {e m d g : ℕ} (w1 : ExecFloat.Binary.toNatBits n = e * 2 ^ 52 + m)
    (w2 : ExecFloat.Binary.toNatBits D = d * 2 ^ 52 + g) (hm : m < 2 ^ 52) (hg : g < 2 ^ 52) (he1 : 1023 ≤ e)
    (he2 : e < 1024 ∨ (e = 1024 ∧ m = 0)) (hd1 : 972 ≤ d ∨ (d = 971 ∧ 2 ^ 51 ≤ g)) (hd2 : d < 1023 ∨ (d = 1023 ∧ g = 0)) :
    ∃ k : ℕ, (atKK n D).toNat = k + 1023 ∧ k ≤ 52 ∧
      (k + 1023) * 2 ^ 52 + d * 2 ^ 52 + g ≤ (e + 1023) * 2 ^ 52 + m + 1125899906842624 ∧
      (e + 1023) * 2 ^ 52 + m + 1125899906842624 < (k + 1023 + 1) * 2 ^ 52 + d * 2 ^ 52 + g := by
  have hT : (F64.bits64 n - F64.bits64 D + wAtSel).toNat =
      (e + 1023) * 2 ^ 52 + m + 1125899906842624 - (d * 2 ^ 52 + g) := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, sp64_bits, sp64_bits, w1, w2,
      show wAtSel.toNat = 1023 * 2 ^ 52 + 1125899906842624 from by
        decide]
    omega
  have hkk : (atKK n D).toNat =
      ((e + 1023) * 2 ^ 52 + m + 1125899906842624 - (d * 2 ^ 52 + g)) / 2 ^ 52 := by
    unfold atKK; rw [BitVec.toNat_ushiftRight, hT, Nat.shiftRight_eq_div_pow]
  refine ⟨((e + 1023) * 2 ^ 52 + m + 1125899906842624 - (d * 2 ^ 52 + g)) / 2 ^ 52 - 1023, ?_, ?_, ?_, ?_⟩
  · rw [hkk]; omega
  all_goals omega

/-- The choice of `k` on `n` and `D`. -/
theorem atKK_spec {n D : Binary64} (fn : Fin64 n) (fD : Fin64 D) (n0 : 1 ≤ val n) (n1 : val n ≤ 2)
    (D0 : 3 / 2 ^ 53 ≤ val D) (D1 : val D ≤ 1) :
    ∃ k : ℕ, (atKK n D).toNat = k + 1023 ∧ k ≤ 52 ∧
      8 / 10 ≤ val n / (2 ^ (k : ℤ) * val D) ∧ val n / (2 ^ (k : ℤ) * val D) ≤ 175 / 100 := by
  have m1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 3 / 2 ^ 53 := by
    refine le_trans ?_ (by norm_num : (2 : ℝ) ^ (-52 : ℤ) ≤ 3 / 2 ^ 53)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨e, m, w1, hm, e1, e2, v1⟩ := word_split fn (m1000.trans (le_trans (by norm_num) n0))
  obtain ⟨d, g, w2, hg, d1, d2, v2⟩ := word_split fD (m1000.trans D0)
  have fr : ∀ {j : ℕ}, j < 2 ^ 52 → (0 : ℝ) ≤ (j : ℝ) / 2 ^ 52 ∧ (j : ℝ) / 2 ^ 52 < 1 := fun h =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; exact_mod_cast h⟩
  obtain ⟨f0, f1⟩ := fr hm
  obtain ⟨g0, g1⟩ := fr hg
  -- the exponents
  have lt_of : ∀ {i j : ℤ}, (2 : ℝ) ^ i < 2 ^ j → i < j := fun h =>
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have p1 := two_zpow_pos ((e : ℤ) - 1023)
  have p2 := two_zpow_pos ((d : ℤ) - 1023)
  have he1 : 1023 ≤ e := by
    have : (0 : ℤ) < (e : ℤ) - 1023 + 1 := lt_of (by
      rw [zpow_add₀ (by norm_num), zpow_zero, zpow_one]
      have := mul_lt_mul_of_pos_left (show 1 + (m : ℝ) / 2 ^ 52 < 2 by linarith only [f1]) p1
      linarith only [this, v1, n0])
    omega
  have he2 : e < 1024 ∨ (e = 1024 ∧ m = 0) := by
    have h1 : (e : ℤ) - 1023 < 2 := lt_of (by
      have := mul_nonneg p1.le f0
      norm_num; linarith only [this, v1, n1])
    by_cases h : e < 1024
    · exact .inl h
    · refine .inr ⟨by omega, ?_⟩
      rw [show (e : ℤ) - 1023 = 1 by omega, zpow_one] at v1
      have h2 : (m : ℝ) / 2 ^ 52 ≤ 0 := by linarith only [v1, n1]
      rw [div_le_iff₀ (by positivity), zero_mul] at h2
      exact_mod_cast le_antisymm h2 (Nat.cast_nonneg m)
  have hd1 : 972 ≤ d ∨ (d = 971 ∧ 2 ^ 51 ≤ g) := by
    have h1 : (-52 : ℤ) < (d : ℤ) - 1023 + 1 := lt_of (by
      rw [zpow_add₀ (by norm_num), zpow_one, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
      have := mul_lt_mul_of_pos_left (show 1 + (g : ℝ) / 2 ^ 52 < 2 by linarith only [g1]) p2
      have e3 : (1 : ℝ) / 2 ^ 52 ≤ 3 / 2 ^ 53 := by norm_num
      linarith only [this, v2, D0, e3])
    by_cases h : 972 ≤ d
    · exact .inl h
    · refine .inr ⟨by omega, ?_⟩
      rw [show (d : ℤ) - 1023 = -52 by omega, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num] at v2
      have h2 : (1 : ℝ) / 2 ≤ (g : ℝ) / 2 ^ 52 := by
        have e3 : (3 : ℝ) / 2 ^ 53 = 1 / 2 ^ 52 * (3 / 2) := by norm_num
        rw [e3, v2] at D0
        linarith only [le_of_mul_le_mul_left D0 (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (2 : ℝ) ^ 51 ≤ g := by linarith only [h2]
      exact_mod_cast h3
  have hd2 : d < 1023 ∨ (d = 1023 ∧ g = 0) := by
    have h1 : (d : ℤ) - 1023 < 1 := lt_of (by
      have := mul_nonneg p2.le g0
      norm_num; linarith only [this, v2, D1])
    by_cases h : d < 1023
    · exact .inl h
    · refine .inr ⟨by omega, ?_⟩
      rw [show (d : ℤ) - 1023 = 0 by omega, zpow_zero, one_mul] at v2
      have h2 : (g : ℝ) / 2 ^ 52 ≤ 0 := by linarith only [v2, D1]
      rw [div_le_iff₀ (by positivity), zero_mul] at h2
      exact_mod_cast le_antisymm h2 (Nat.cast_nonneg g)
  obtain ⟨k, hk, hk52, a1, a2⟩ := atKK_word w1 w2 hm hg he1 he2 hd1 hd2
  refine ⟨k, hk, hk52, ?_⟩
  rw [v1, v2]
  have b1 : (((k + 1023) * 2 ^ 52 + d * 2 ^ 52 + g : ℕ) : ℝ) ≤
      (((e + 1023) * 2 ^ 52 + m + 1125899906842624 : ℕ) : ℝ) := by exact_mod_cast a1
  have b2 : (((e + 1023) * 2 ^ 52 + m + 1125899906842624 : ℕ) : ℝ) <
      (((k + 1023 + 1) * 2 ^ 52 + d * 2 ^ 52 + g : ℕ) : ℝ) := by exact_mod_cast a2
  push_cast at b1 b2
  refine sel_quot f0 f1 g0 g1 ?_ ?_ <;>
    push_cast <;> linarith only [b1, b2]

end Mathri.Asinh
