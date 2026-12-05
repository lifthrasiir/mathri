/-
π to 2^-228, from FloatLib's Machin enclosure of π/4 (`piQuarter_bounds`). Mathlib's decimal
bounds stop at 10^-20, too coarse for Payne–Hanek tables and for distances to multiples of π
beyond 2^15.
-/
import FloatLib.Numerics.Enclosure.Constants.Proof

namespace Mathri.Real

/-- A lower bound of π: `⌊π·2^230⌋ - 1` over `2^230`. -/
def piLo : ℚ := 5420618905004357163313551884557751754721900482898837774377646313875002 / 2 ^ 230

/-- An upper bound of π: `⌈π·2^230⌉ + 1` over `2^230`. -/
def piHi : ℚ := 5420618905004357163313551884557751754721900482898837774377646313875005 / 2 ^ 230

private theorem machin_lo : piLo < 4 * (FloatLib.Numerics.Enclosure.piQuarter 50).lo := by
  decide +kernel

private theorem machin_hi : 4 * (FloatLib.Numerics.Enclosure.piQuarter 50).hi < piHi := by
  decide +kernel

theorem piLo_lt : (piLo : ℝ) < Real.pi := by
  obtain ⟨h, -, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 50
  have : (piLo : ℝ) < 4 * ((FloatLib.Numerics.Enclosure.piQuarter 50).lo : ℝ) := by
    exact_mod_cast machin_lo
  linarith

theorem lt_piHi : Real.pi < piHi := by
  obtain ⟨-, h, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 50
  have : 4 * ((FloatLib.Numerics.Enclosure.piQuarter 50).hi : ℝ) < piHi := by
    exact_mod_cast machin_hi
  linarith

end Mathri.Real
