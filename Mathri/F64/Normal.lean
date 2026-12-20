/-
A positive finite binary64 in the normal range: `xs54` scales a subnormal `x` by `2^54` (exactly),
giving a normal word (`xs54_spec`); a positive value of at least `2^-1022` has a normal word
(`normal_word`), whose value is `(2^52 + fr)·2^(E - 1075)` (`val_ws`). Used by the binary64
`rsqrt_cr` and `cbrt_cr`.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The input scaled into the normal range. -/
noncomputable def xs54 (m : Mode) (x : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits x < 2 ^ 52 then
    mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000) else x

/-- `2^54`. -/
private theorem two54 : Fin64 (ExecFloat.Binary.ofNatBits 0x4350000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x4350000000000000 : Binary64) = 2 ^ 54 := by
  have h := val_ofNatBits_normal false 1077 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h.2]; exact ⟨h.1, by norm_num⟩

/-- A positive finite binary64 has a word below `2^63`, not zero, below `2047·2^52`. -/
private theorem posWord_lt {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2047 * 2 ^ 52 := by
  obtain ⟨-, hs2, -, hs4⟩ := val_word_sign x hx
  have hf := sp64_fin_lt hx
  have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; have := hs2 (by omega); linarith only [this, hpos]
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => by
    have := hs4 h; linarith only [this, hpos]
  omega

/-- A positive finite binary64 of at least `2^-1022` has a normal word below `2^63`. -/
theorem normal_word {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2047 * 2 ^ 52 := by
  obtain ⟨-, hw⟩ := posWord_lt hx hpos
  refine ⟨?_, hw⟩
  by_contra hc
  have := abs_lt_of_word hx (T := 1) le_rfl (by omega)
  rw [abs_of_pos hpos] at this
  norm_num at this h
  linarith only [this, h]

/-- **The scaled input**: exactly `x·2^adj`, with a normal word. -/
theorem xs54_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (xs54 m x) ∧
      val (xs54 m x) = val x * 2 ^ (if ExecFloat.Binary.toNatBits x < 2 ^ 52 then 54 else 0 : ℕ) ∧
      2 ^ 52 ≤ ExecFloat.Binary.toNatBits (xs54 m x) ∧
      ExecFloat.Binary.toNatBits (xs54 m x) < 2047 * 2 ^ 52 := by
  obtain ⟨hW0, hW⟩ := posWord_lt hx hpos
  unfold xs54
  split_ifs with hs
  · -- subnormal: `x = W·2^-1074`
    have hv : val x = (ExecFloat.Binary.toNatBits x : ℝ) * 2 ^ (-1074 : ℤ) := by
      rw [val_of_word_sub x (by omega), ite_eq_right (by omega), one_mul,
        Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x < 2 ^ 52)]
    obtain ⟨f2, v2⟩ := two54
    have hprod : val x * val (ExecFloat.Binary.ofNatBits 0x4350000000000000 : Binary64) =
        ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) * 2 ^ (-1020 : ℤ) := by
      rw [v2, hv]; push_cast
      rw [show (-1020 : ℤ) = -1074 + 54 by norm_num, zpow_add₀ (by norm_num)]; norm_num; ring
    have hW' : ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) < 2 ^ 52 := by exact_mod_cast hs
    have hW1 : (1 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) := by exact_mod_cast hW0
    obtain ⟨fy, vy⟩ := mulM_spec m hx f2 (by
      rw [hprod, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      calc ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) * 2 ^ (-1020 : ℤ) ≤ 2 ^ 52 * 2 ^ (-1020 : ℤ) :=
            mul_le_mul_of_nonneg_right hW'.le (by positivity)
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
    have hg := onGrid_of_int (ExecFloat.Binary.toNatBits x : ℤ) (-1020)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x < 2 ^ 53))
      (by norm_num)
    rw [hprod, roundAtM_of_onGrid m hg] at vy
    have hval : val (mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000)) =
        ((ExecFloat.Binary.toNatBits x : ℤ) : ℝ) * 2 ^ (-1020 : ℤ) := vy
    have hp : 0 < val (mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000)) := by
      rw [hval]; positivity
    have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000)) := by
      rw [hval]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 * 2 ^ (-1020 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hW1 (by positivity)
    obtain ⟨n1, n2⟩ := normal_word fy hp hn
    refine ⟨fy, ?_, n1, n2⟩
    rw [hval, hv]; push_cast
    rw [show (-1020 : ℤ) = -1074 + 54 by norm_num, zpow_add₀ (by norm_num)]; norm_num; ring
  · exact ⟨hx, by norm_num, by omega, hW⟩

/-- The value of a normal word below `2^63`. -/
theorem val_ws {y : Binary64} (hy : Fin64 y) (h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y)
    (h2 : ExecFloat.Binary.toNatBits y < 2047 * 2 ^ 52) :
    val y = ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) *
      2 ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  rw [val_word hy (by omega), ite_eq_left (by omega), one_mul,
    Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits y < 2 ^ 63)]
  rfl

end Mathri.F64
