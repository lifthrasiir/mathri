/-
The words of the binary32 `expm1` programs against the values: the thresholds on `|x|`
(`ax = word & 0x7fffffff`) are those of the constants below, the sign bit is the sign of `x`, and
`±0` are the only words with `ax = 0`.
-/
module

public import Mathri.F32.Cmp
public import Mathri.F32.Sign
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Expm1

open Mathri.F32 FloatLib.Floats

/-- **A threshold on `ax`** is one on `|x|`. -/
theorem ax_lt_iff {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < c ↔ |val x| < wordAbs32 c := by
  obtain ⟨h1, h2, h3⟩ := word_cmp32 hx hc
  refine ⟨h1, fun h => ?_⟩
  by_contra hn
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact absurd (h3 h') (not_lt.2 h.le)
  · have := h2 (by omega); linarith only [this, h]

/-- **The sign bit** of a finite nonzero `x` is the sign of `x`. -/
theorem neg_iff {x : Binary32} (hx : Fin32 x) (h0 : val x ≠ 0) :
    2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ↔ val x < 0 := by
  obtain ⟨hp, hn, -, -⟩ := val_word_sign x hx
  constructor
  · intro h; exact lt_of_le_of_ne (hn h) h0
  · intro h; by_contra hc; push Not at hc; linarith only [hp hc, h]

/-- The zeros: a finite `x` of value `0` is `+0` or `-0`. -/
theorem zero_cases {x : Binary32} (hx : Fin32 x) (h0 : val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (val_word_sign x hx).2.2.1 hc h0
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega

/-! ## The thresholds -/

theorem wa25 : wordAbs32 0x33000000 = 1 / 2 ^ 25 := by norm_num [wordAbs32]
theorem wa12 : wordAbs32 0x39800000 = 1 / 2 ^ 12 := by norm_num [wordAbs32]
theorem wa10 : wordAbs32 0x3a800000 = 1 / 2 ^ 10 := by norm_num [wordAbs32]
theorem wa18 : wordAbs32 0x41900000 = 18 := by norm_num [wordAbs32]
theorem waHi : wordAbs32 0x42b17218 = 11629080 / 2 ^ 17 := by norm_num [wordAbs32]
theorem waInf : wordAbs32 0x7f800000 = 2 ^ 128 := by norm_num [wordAbs32]

end Mathri.Expm1
