/-
The fact behind the tiny branch of the binary64 `atan2pi` (`Mathri.Atanpi.a2pFixIR`), on reals:
below `2^-55`, `Q` is within `2^-100` relative of `arctan Q` (`atan_tiny100`).
-/
module

public import Mathri.F64.EFT
import Mathri.Atan.F64.SpecKer
import Mathri.F64.Ops
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Below `2^-55`, `Q` is within `2^-100` relative of `arctan Q`. -/
theorem atan_tiny100 {Q : ℝ} (h0 : 0 ≤ Q) (h : Q ≤ 1 / 2 ^ 55) :
    |Q - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 100 := by
  have hQ : |Q| = Q := abs_of_nonneg h0
  have hs : Q ^ 2 ≤ 1 / 2 ^ 110 := by
    calc Q ^ 2 ≤ (1 / 2 ^ 55) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 1 / 2 ^ 110 := by norm_num
  have hx1 : |Q| < 1 := by rw [hQ]; exact h.trans_lt (by norm_num)
  have he := Mathri.Real.atan_series_err hx1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, pow_one, Nat.cast_zero, mul_zero, zero_add,
    div_one] at he
  have hs1 : 0 < 1 - Q ^ 2 := by linarith only [hs]
  have he' : |Real.arctan Q - Q| * (1 - Q ^ 2) ≤ |Q| * Q ^ 2 := by rwa [le_div_iff₀ hs1] at he
  have h1 : |Q| * Q ^ 2 ≤ |Q| * (1 / 2 ^ 110) := mul_le_mul_of_nonneg_left hs (abs_nonneg Q)
  have h2 : |Real.arctan Q - Q| * (1 - 1 / 2 ^ 110) ≤ |Real.arctan Q - Q| * (1 - Q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) (abs_nonneg _)
  have h3 : |Q| - |Real.arctan Q - Q| ≤ |Real.arctan Q| := by
    have := abs_sub_abs_le_abs_sub Q (Real.arctan Q)
    rw [abs_sub_comm] at this; linarith only [this]
  rw [abs_of_nonneg (Real.arctan_nonneg.2 h0)] at h3
  rw [abs_sub_comm]
  linarith only [he', h1, h2, h3, abs_nonneg (Real.arctan Q - Q), hQ]

end Mathri.Atanpi
