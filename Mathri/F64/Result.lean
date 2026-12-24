/-
What a binary64 function promises of its real result `r`, `±∞` included: correct rounding
(`RN64`) and within `2^p` ulp (`Close64`).
-/
module

public import Mathri.F64.Directed
import Mathri.Promise

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats

/-- The binary64 overflow threshold: from it up, `RN` gives `+∞`. -/
irreducible_def ovf64 : ℝ := 2 ^ 1024 - 2 ^ 970

/-- The largest finite binary64 value. -/
irreducible_def max64 : ℝ := 2 ^ 1024 - 2 ^ 971

/-- `±∞` in binary64, with the sign of `r`. -/
noncomputable def infOf64 (r : ℝ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if r < 0 then 0xfff0000000000000 else 0x7ff0000000000000)

/-- Correct rounding of a real result: `RN(r)` below the overflow threshold, `±∞` from it up. -/
def RN64 (z : Binary64) (r : ℝ) : Prop :=
  (|r| < ovf64 → Fin64 z ∧ val z = Formats.BinaryInterchange.Model.roundAt fmt r) ∧
  (ovf64 ≤ |r| → z = infOf64 r)

/-- Within `2^p` ulp of a real result, or `±∞` where a value within `2^p` ulp of it lies beyond
the largest finite value. -/
def Close64 (z : Binary64) (r : ℝ) (p : ℤ) : Prop :=
  (Fin64 z ∧ |val z - r| ≤ 2 ^ p * ulp r) ∨
    (z = infOf64 r ∧ max64 < |r| + 2 ^ p * ulp r)

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`, `±∞` included. -/
theorem Close64.mono {z : Binary64} {r : ℝ} {m n : ℤ} (h : Close64 z r m) (hmn : m ≤ n) :
    Close64 z r n := by
  have hu : 0 ≤ ulp r := by
    obtain ⟨c, -, hc, -⟩ := ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * ulp r ≤ 2 ^ n * ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl (close_mono h hmn)
  · exact Or.inr ⟨hz, by linarith only [hb, hp]⟩

set_option maxRecDepth 10000 in
/-- Correct rounding is within `2^n` ulp for `n ≥ 0`, `±∞` included. -/
theorem RN64.close {z : Binary64} {r : ℝ} (h : RN64 z r) {n : ℤ} (hn : 0 ≤ n) :
    Close64 z r n := by
  by_cases hr : |r| < ovf64
  · exact Or.inl (close_of_rn (h.1 hr) hn)
  · refine Or.inr ⟨h.2 (not_lt.1 hr), ?_⟩
    have hu : 0 ≤ 2 ^ n * ulp r := by
      obtain ⟨c, -, hc, -⟩ := ulp_spec r
      exact mul_nonneg (by positivity) (hc ▸ (zpow_pos (by norm_num) c).le)
    have : max64 < ovf64 := by
      rw [max64_def, ovf64_def]
      exact sub_lt_sub_left (pow_lt_pow_right₀ (by norm_num) (by norm_num)) _
    linarith only [not_lt.1 hr, this, hu]

end Mathri.F64
